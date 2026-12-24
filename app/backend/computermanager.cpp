#include "computermanager.h"
#include "boxartmanager.h"
#include "nvhttp.h"
#include "nvpairingmanager.h"

#include <Limelight.h>
#include <QtEndian>

#include <QThread>
#include <QThreadPool>
#include <QCoreApplication>
#include <QRandomGenerator>
#include <QJsonArray>
#include <QJsonDocument>
#include <QJsonObject>
#include <QNetworkAccessManager>
#include <QNetworkReply>
#include <QNetworkRequest>
#include <QUrl>
#include <QEventLoop>
#include <QHostInfo>
#include <QRegularExpression>
#include <QDateTime>
#include <QFile>
#include <QNetworkInterface>
#include <utility>

#define SER_HOSTS "hosts"
#define SER_HOSTS_BACKUP "hostsbackup"

struct LocalMachineIdentity
{
    QString sunshineUuid;
    QString localHostName;
    QSet<QString> localIps;
    QSet<QByteArray> localMacs;
};

static QString normalizeHostName(const QString& raw)
{
    QString s = raw.trimmed().toLower();
    if (s.endsWith(".local")) {
        s.chop(6);
    }
    const int dotIdx = s.indexOf('.');
    if (dotIdx > 0 && QHostAddress(s).isNull()) {
        // Strip domain suffix for plain hostnames (not IP literals)
        s = s.left(dotIdx);
    }
    return s;
}

static QString normalizeIpLiteral(const QString& raw)
{
    QString s = raw.trimmed();
    if (s.startsWith('[') && s.endsWith(']') && s.size() > 2) {
        s = s.mid(1, s.size() - 2);
    }
    const int pctIdx = s.indexOf('%');
    if (pctIdx > 0) {
        s = s.left(pctIdx);
    }
    QHostAddress addr(s);
    if (addr.isNull()) {
        return s.toLower();
    }
    bool okV4 = false;
    const quint32 v4 = addr.toIPv4Address(&okV4);
    if (okV4 && addr.protocol() == QAbstractSocket::IPv6Protocol) {
        return QHostAddress(v4).toString().toLower();
    }
    return addr.toString().toLower();
}

static QString readLocalSunshineUuid()
{
    QStringList candidates;
#if defined(Q_OS_WIN32)
    candidates << "C:/Program Files/Sunshine/config/sunshine_state.json"
               << "C:/ProgramData/Sunshine/config/sunshine_state.json";
    const QString localAppData = qEnvironmentVariable("LOCALAPPDATA");
    if (!localAppData.isEmpty()) {
        candidates << (localAppData + "/Sunshine/sunshine_state.json");
    }
#else
    const QString home = qEnvironmentVariable("HOME");
    if (!home.isEmpty()) {
        candidates << (home + "/.config/sunshine/sunshine_state.json");
    }
    candidates << "/etc/sunshine/sunshine_state.json";
#endif
    for (const QString& path : std::as_const(candidates)) {
        QFile file(path);
        if (!file.open(QIODevice::ReadOnly)) {
            continue;
        }
        const QJsonDocument doc = QJsonDocument::fromJson(file.readAll());
        if (!doc.isObject()) {
            continue;
        }
        const QJsonObject obj = doc.object();
        QString uid = obj.value("root").toObject().value("uniqueid").toString().trimmed();
        if (uid.isEmpty()) {
            uid = obj.value("uniqueid").toString().trimmed();
        }
        if (!uid.isEmpty()) {
            return uid.toLower();
        }
    }
    return QString();
}

static LocalMachineIdentity detectLocalMachineIdentity()
{
    LocalMachineIdentity id;
    id.sunshineUuid = readLocalSunshineUuid();
    id.localHostName = normalizeHostName(QHostInfo::localHostName());
    id.localIps.insert("127.0.0.1");
    id.localIps.insert("::1");
    id.localIps.insert("localhost");

    const QList<QNetworkInterface> ifaces = QNetworkInterface::allInterfaces();
    for (const QNetworkInterface& iface : ifaces) {
        if ((iface.flags() & QNetworkInterface::IsUp) == 0) {
            continue;
        }
        const QList<QNetworkAddressEntry> entries = iface.addressEntries();
        for (const QNetworkAddressEntry& entry : entries) {
            const QString norm = normalizeIpLiteral(entry.ip().toString());
            if (!norm.isEmpty()) {
                id.localIps.insert(norm);
            }
        }
        if ((iface.flags() & QNetworkInterface::IsLoopBack) == 0) {
            const QString macStr = iface.hardwareAddress().trimmed();
            if (!macStr.isEmpty() && macStr != "00:00:00:00:00:00") {
                QByteArray macBytes;
                const QStringList octets = macStr.split(':');
                if (octets.size() == 6) {
                    bool valid = true;
                    for (const QString& oct : octets) {
                        bool ok = false;
                        int val = oct.toInt(&ok, 16);
                        if (!ok) {
                            valid = false;
                            break;
                        }
                        macBytes.append(static_cast<char>(val));
                    }
                    if (valid && macBytes != QByteArray(6, '\0')) {
                        id.localMacs.insert(macBytes);
                    }
                }
            }
        }
    }
    return id;
}

static bool isLocalIpString(const LocalMachineIdentity& local, const QString& rawHostOrIp)
{
    const QString norm = normalizeIpLiteral(rawHostOrIp);
    if (norm.isEmpty()) {
        return false;
    }
    if (norm.startsWith("127.") || norm == "::1" || norm == "localhost") {
        return true;
    }
    if (local.localIps.contains(norm)) {
        return true;
    }
    if (!local.localHostName.isEmpty() && QHostAddress(norm).isNull()) {
        if (normalizeHostName(norm) == local.localHostName) {
            return true;
        }
    }
    return false;
}

static bool isLocalMachineEntry(const LocalMachineIdentity& local,
                                const QString& uuid,
                                const QString& hostOrIp,
                                const QString& localIp,
                                const QString& hardwareName,
                                const QByteArray& macAddress)
{
    if (!uuid.trimmed().isEmpty() && !local.sunshineUuid.isEmpty() &&
        uuid.trimmed().compare(local.sunshineUuid, Qt::CaseInsensitive) == 0) {
        return true;
    }
    if (isLocalIpString(local, hostOrIp) || isLocalIpString(local, localIp)) {
        return true;
    }
    if (!hardwareName.trimmed().isEmpty() && !local.localHostName.isEmpty() &&
        normalizeHostName(hardwareName) == local.localHostName) {
        return true;
    }
    if (!macAddress.isEmpty() && local.localMacs.contains(macAddress)) {
        return true;
    }
    return false;
}

static bool isLocalComputer(const LocalMachineIdentity& local, const NvComputer* computer)
{
    if (computer == nullptr) {
        return false;
    }
    const QString activeHost = computer->activeAddress.isNull() ? QString() : computer->activeAddress.address();
    const QString localHost = computer->localAddress.isNull() ? QString() : computer->localAddress.address();
    const QString manualHost = computer->manualAddress.isNull() ? QString() : computer->manualAddress.address();
    if (isLocalMachineEntry(local, computer->uuid, activeHost, localHost, computer->name, computer->macAddress)) {
        return true;
    }
    return !manualHost.isEmpty() && isLocalIpString(local, manualHost);
}

class PcMonitorThread : public QThread
{
    Q_OBJECT

#define TRIES_BEFORE_OFFLINING 2
#define POLLS_PER_APPLIST_FETCH 10

public:
    PcMonitorThread(NvComputer* computer)
        : m_Computer(computer)
    {
        setObjectName("Polling thread for " + computer->name);
    }

private:
    bool tryPollComputer(QNetworkAccessManager* nam, NvAddress address, bool& changed)
    {
        NvHTTP http(address, 0, m_Computer->serverCert, !m_Computer->isNvidiaServerSoftware, nam);

        QString serverInfo;
        try {
            serverInfo = http.getServerInfo(NvHTTP::NvLogLevel::NVLL_NONE, true);
        } catch (...) {
            return false;
        }

        NvComputer newState(http, serverInfo);

        // Ensure the machine that responded is the one we intended to contact
        if (m_Computer->uuid.compare(newState.uuid, Qt::CaseInsensitive) != 0) {
            qInfo() << "Found unexpected PC" << newState.name << "looking for" << m_Computer->name;
            return false;
        }

        changed = m_Computer->update(newState);
        return true;
    }

    bool updateAppList(QNetworkAccessManager* nam, bool& changed)
    {
        NvHTTP http(m_Computer, nam);

        QVector<NvApp> appList;

        try {
            appList = http.getAppList();
            if (appList.isEmpty()) {
                return false;
            }
        } catch (...) {
            return false;
        }

        QWriteLocker lock(&m_Computer->lock);
        changed = m_Computer->updateAppList(appList);
        return true;
    }

    void run() override
    {
        // Reduce the power and performance impact of our
        // computer status polling while it's running.
        setPriority(QThread::LowPriority);
#if QT_VERSION >= QT_VERSION_CHECK(6, 9, 0)
        setServiceLevel(QThread::QualityOfService::Eco);
#endif

        // Share the QNetworkAccessManager to conserve resources when polling.
        // Each instance creates a worker thread, so sharing them ensures that
        // we are not spamming a new thread for every single polling attempt.
        //
        // Since QThread inherit the priority of the current thread, this also
        // ensures that the NAM's worker thread will inherit our lower priority.
        QNetworkAccessManager nam;

        // Always fetch the applist the first time
        int pollsSinceLastAppListFetch = POLLS_PER_APPLIST_FETCH;
        while (!isInterruptionRequested()) {
            bool stateChanged = false;
            bool online = false;
            bool wasOnline = m_Computer->state == NvComputer::CS_ONLINE;
            for (int i = 0; i < (wasOnline ? TRIES_BEFORE_OFFLINING : 1) && !online; i++) {
                for (auto& address : m_Computer->uniqueAddresses()) {
                    if (isInterruptionRequested()) {
                        return;
                    }

                    if (tryPollComputer(&nam, address, stateChanged)) {
                        if (!wasOnline) {
                            qInfo() << m_Computer->name << "is now online at" << m_Computer->activeAddress.toString();
                        }
                        online = true;
                        break;
                    }
                }
            }

            // Check if we failed after all retry attempts
            // Note: we don't need to acquire the read lock here,
            // because we're on the writing thread.
            if (!online && m_Computer->state != NvComputer::CS_OFFLINE) {
                qInfo() << m_Computer->name << "is now offline";
                m_Computer->state = NvComputer::CS_OFFLINE;
                stateChanged = true;
            }

            // Grab the applist if it's empty or it's been long enough that we need to refresh
            pollsSinceLastAppListFetch++;
            if (m_Computer->state == NvComputer::CS_ONLINE &&
                    m_Computer->pairState == NvComputer::PS_PAIRED &&
                    (m_Computer->appList.isEmpty() || pollsSinceLastAppListFetch >= POLLS_PER_APPLIST_FETCH)) {
                // Notify prior to the app list poll since it may take a while, and we don't
                // want to delay onlining of a machine, especially if we already have a cached list.
                if (stateChanged) {
                    emit computerStateChanged(m_Computer);
                    stateChanged = false;
                }

                if (updateAppList(&nam, stateChanged)) {
                    pollsSinceLastAppListFetch = 0;
                }
            }

            if (stateChanged) {
                // Tell anyone listening that we've changed state
                emit computerStateChanged(m_Computer);
            }

            // Wait a bit to poll again, but do it in 100 ms chunks
            // so we can be interrupted reasonably quickly.
            // FIXME: QWaitCondition would be better.
            for (int i = 0; i < 30 && !isInterruptionRequested(); i++) {
                QThread::msleep(100);
            }
        }
    }

signals:
   void computerStateChanged(NvComputer* computer);

private:
    NvComputer* m_Computer;
};

ComputerManager::ComputerManager(StreamingPreferences* prefs)
    : m_Prefs(prefs),
      m_PollingRef(0),
      m_MdnsBrowser(nullptr),
      m_CompatFetcher(nullptr),
      m_NeedsDelayedFlush(false),
      m_CoordSyncInProgress(false)
{
    QSettings settings;

    // If there's a hosts backup copy, we must have failed to commit
    // a previous update before exiting. Restore the backup now.
    int hosts = settings.beginReadArray(SER_HOSTS_BACKUP);
    if (hosts == 0) {
        // If there's no host backup, read from the primary location.
        settings.endArray();
        hosts = settings.beginReadArray(SER_HOSTS);
    }

    // Inflate our hosts from QSettings, skipping/folding any legacy duplicates.
    bool hadDuplicates = false;
    for (int i = 0; i < hosts; i++) {
        settings.setArrayIndex(i);
        NvComputer* computer = new NvComputer(settings);
        if (computer->uuid.trimmed().isEmpty()) {
            delete computer;
            hadDuplicates = true;
            continue;
        }
        NvComputer* existing = findKnownHostByUuidLocked(computer->uuid);
        if (existing != nullptr) {
            if (existing->serverCert.isNull() && !computer->serverCert.isNull()) {
                existing->serverCert = computer->serverCert;
            }
            if (existing->coordDeviceId.isEmpty() && !computer->coordDeviceId.isEmpty()) {
                existing->coordDeviceId = computer->coordDeviceId;
            }
            delete computer;
            hadDuplicates = true;
            continue;
        }
        m_KnownHosts[computer->uuid] = computer;
        m_LastSerializedHosts[computer->uuid] = *computer;
    }
    settings.endArray();

    if (deduplicateLoadedHosts()) {
        hadDuplicates = true;
    }

    // Fetch latest compatibility data asynchronously
    m_CompatFetcher.start();

    // Start the delayed flush thread to handle saveHosts() calls
    m_DelayedFlushThread = new DelayedFlushThread(this);
    m_DelayedFlushThread->start();

    if (hadDuplicates) {
        saveHosts();
    }

    // To quit in a timely manner, we must block additional requests
    // after we receive the aboutToQuit() signal. This is necessary
    // because NvHTTP uses aboutToQuit() to abort requests in progress
    // while quitting, however this is a one time signal - additional
    // requests would not be aborted and block termination.
    connect(QCoreApplication::instance(), &QCoreApplication::aboutToQuit, this, &ComputerManager::handleAboutToQuit);
}

ComputerManager::~ComputerManager()
{
    // Stop the delayed flush thread before acquiring the lock in write mode
    // to avoid deadlocking with a flush that needs the lock in read mode.
    {
        // Wake the delayed flush thread
        m_DelayedFlushThread->requestInterruption();
        m_DelayedFlushCondition.wakeOne();

        // Wait for it to terminate (and finish any pending flush)
        m_DelayedFlushThread->wait();
        delete m_DelayedFlushThread;

        // Delayed flushes should have completed by now
        Q_ASSERT(!m_NeedsDelayedFlush);
    }

    QWriteLocker lock(&m_Lock);

    // Delete machines that haven't been resolved yet
    while (!m_PendingResolution.isEmpty()) {
        MdnsPendingComputer* computer = m_PendingResolution.first();
        delete computer;
        m_PendingResolution.removeFirst();
    }

    // Delete the browser to stop discovery
    delete m_MdnsBrowser;
    m_MdnsBrowser = nullptr;

    // Interrupt polling
    for (ComputerPollingEntry* entry : std::as_const(m_PollEntries)) {
        entry->interrupt();
    }

    // Delete all polling entries (and associated threads)
    for (ComputerPollingEntry* entry : std::as_const(m_PollEntries)) {
        delete entry;
    }

    // Destroy all NvComputer objects now that polling is halted
    for (NvComputer* computer : std::as_const(m_KnownHosts)) {
        delete computer;
    }
}

void DelayedFlushThread::run() {
    for (;;) {
        // Wait for a delayed flush request or an interruption
        {
            QMutexLocker locker(&m_ComputerManager->m_DelayedFlushMutex);

            while (!QThread::currentThread()->isInterruptionRequested() && !m_ComputerManager->m_NeedsDelayedFlush) {
                m_ComputerManager->m_DelayedFlushCondition.wait(&m_ComputerManager->m_DelayedFlushMutex);
            }

            // Bail without flushing if we woke up for an interruption alone.
            // If we have both an interruption and a flush request, do the flush.
            if (!m_ComputerManager->m_NeedsDelayedFlush) {
                Q_ASSERT(QThread::currentThread()->isInterruptionRequested());
                break;
            }

            // Reset the delayed flush flag to ensure any racing saveHosts() call will set it again
            m_ComputerManager->m_NeedsDelayedFlush = false;

            // Update the last serialized hosts map under the delayed flush mutex
            m_ComputerManager->m_LastSerializedHosts.clear();
            for (const NvComputer* computer : std::as_const(m_ComputerManager->m_KnownHosts)) {
                // Copy the current state of the NvComputer to allow us to check later if we need
                // to serialize it again when attribute updates occur.
                QReadLocker computerLock(&computer->lock);
                m_ComputerManager->m_LastSerializedHosts[computer->uuid] = *computer;
            }
        }

        // Perform the flush
        {
            QSettings settings;

            // First, write to the backup location
            settings.beginWriteArray(SER_HOSTS_BACKUP);
            {
                QReadLocker lock(&m_ComputerManager->m_Lock);
                int i = 0;
                for (const NvComputer* computer : std::as_const(m_ComputerManager->m_KnownHosts)) {
                    settings.setArrayIndex(i++);
                    computer->serialize(settings, false);
                }
            }
            settings.endArray();

            // Next, write to the primary location
            settings.remove(SER_HOSTS);
            settings.beginWriteArray(SER_HOSTS);
            {
                QReadLocker lock(&m_ComputerManager->m_Lock);
                int i = 0;
                for (const NvComputer* computer : std::as_const(m_ComputerManager->m_KnownHosts)) {
                    settings.setArrayIndex(i++);
                    computer->serialize(settings, true);
                }
            }
            settings.endArray();

            // Finally, delete the backup copy
            settings.remove(SER_HOSTS_BACKUP);
        }
    }
}

void ComputerManager::saveHosts()
{
    Q_ASSERT(m_DelayedFlushThread != nullptr && m_DelayedFlushThread->isRunning());

    // Punt to a worker thread because QSettings on macOS can take ages (> 500 ms)
    // to persist our host list to disk (especially when a host has a bunch of apps).
    QMutexLocker locker(&m_DelayedFlushMutex);
    m_NeedsDelayedFlush = true;
    m_DelayedFlushCondition.wakeOne();
}

QHostAddress ComputerManager::getBestGlobalAddressV6(QVector<QHostAddress> &addresses)
{
    for (const QHostAddress& address : addresses) {
        if (address.protocol() == QAbstractSocket::IPv6Protocol) {
            if (address.isInSubnet(QHostAddress("fe80::"), 10)) {
                // Link-local
                continue;
            }

            if (address.isInSubnet(QHostAddress("fec0::"), 10)) {
                qInfo() << "Ignoring site-local address:" << address;
                continue;
            }

            if (address.isInSubnet(QHostAddress("fc00::"), 7)) {
                qInfo() << "Ignoring ULA:" << address;
                continue;
            }

            if (address.isInSubnet(QHostAddress("2002::"), 16)) {
                qInfo() << "Ignoring 6to4 address:" << address;
                continue;
            }

            if (address.isInSubnet(QHostAddress("2001::"), 32)) {
                qInfo() << "Ignoring Teredo address:" << address;
                continue;
            }

            return address;
        }
    }

    return QHostAddress();
}

void ComputerManager::startPolling()
{
    bool shouldSyncCoord = false;
    {
        QWriteLocker lock(&m_Lock);

        if (++m_PollingRef > 1) {
            return;
        }

        if (m_Prefs->enableMdns) {
            // Start an MDNS query for GameStream hosts
            m_MdnsServer.reset(new QMdnsEngine::Server());
            m_MdnsBrowser = new QMdnsEngine::Browser(m_MdnsServer.data(), "_nvstream._tcp.local.");
            connect(m_MdnsBrowser, &QMdnsEngine::Browser::serviceAdded,
                    this, [this](const QMdnsEngine::Service& service) {
                qInfo() << "Discovered mDNS host:" << service.hostname();

                MdnsPendingComputer* pendingComputer = new MdnsPendingComputer(m_MdnsServer, service);
                connect(pendingComputer, &MdnsPendingComputer::resolvedHost,
                        this, &ComputerManager::handleMdnsServiceResolved);
                m_PendingResolution.append(pendingComputer);
            });
        }
        else {
            qWarning() << "mDNS is disabled by user preference";
        }

        // Start polling threads for each known host
        QMapIterator<QString, NvComputer*> i(m_KnownHosts);
        while (i.hasNext()) {
            i.next();
            startPollingComputer(i.value());
        }

        shouldSyncCoord = m_Prefs->enableCoordination;
    }

    if (shouldSyncCoord) {
        syncCoordinationHosts();
    }
}

// Must hold m_Lock for write
void ComputerManager::startPollingComputer(NvComputer* computer)
{
    if (m_PollingRef == 0) {
        return;
    }

    ComputerPollingEntry* pollingEntry;

    if (!m_PollEntries.contains(computer->uuid)) {
        pollingEntry = m_PollEntries[computer->uuid] = new ComputerPollingEntry();
    }
    else {
        pollingEntry = m_PollEntries[computer->uuid];
    }

    if (!pollingEntry->isActive()) {
        PcMonitorThread* thread = new PcMonitorThread(computer);
        connect(thread, &PcMonitorThread::computerStateChanged,
                this, &ComputerManager::handleComputerStateChanged);
        pollingEntry->setActiveThread(thread);
        thread->start();
    }
}

void ComputerManager::handleMdnsServiceResolved(MdnsPendingComputer* computer,
                                                QVector<QHostAddress>& addresses)
{
    QHostAddress v6Global = getBestGlobalAddressV6(addresses);
    bool added = false;

    // Add the host using the IPv4 address
    for (const QHostAddress& address : std::as_const(addresses)) {
        if (address.protocol() == QAbstractSocket::IPv4Protocol) {
            // NB: We don't just call addNewHost() here with v6Global because the IPv6
            // address may not be reachable (if the user hasn't installed the IPv6 helper yet
            // or if this host lacks outbound IPv6 capability). We want to add IPv6 even if
            // it's not currently reachable.
            addNewHost(NvAddress(address, computer->port()),
                       true, computer->hostname(),
                       NvAddress(v6Global, computer->port()));
            added = true;
            break;
        }
    }

    if (!added) {
        // If we get here, there wasn't an IPv4 address so we'll do it v6-only
        for (const QHostAddress& address : std::as_const(addresses)) {
            if (address.protocol() == QAbstractSocket::IPv6Protocol) {
                // Use a link-local or site-local address for the "local address"
                if (address.isInSubnet(QHostAddress("fe80::"), 10) ||
                        address.isInSubnet(QHostAddress("fec0::"), 10) ||
                        address.isInSubnet(QHostAddress("fc00::"), 7)) {
                    addNewHost(NvAddress(address, computer->port()),
                               true, computer->hostname(),
                               NvAddress(v6Global, computer->port()));
                    break;
                }
            }
        }
    }

    m_PendingResolution.removeOne(computer);
    computer->deleteLater();
}

void ComputerManager::saveHost(NvComputer *computer)
{
    // If no serializable properties changed, don't bother saving hosts
    QMutexLocker lock(&m_DelayedFlushMutex);
    QReadLocker computerLock(&computer->lock);
    if (!m_LastSerializedHosts.value(computer->uuid).isEqualSerialized(*computer)) {
        // Queue a request for a delayed flush to QSettings outside of the lock
        computerLock.unlock();
        lock.unlock();
        saveHosts();
    }
}

void ComputerManager::handleComputerStateChanged(NvComputer* computer)
{
    emit computerStateChanged(computer);

    if (computer->pendingQuit && computer->currentGameId == 0) {
        computer->pendingQuit = false;
        emit quitAppCompleted(QVariant());
    }

    // Save updates to this host
    saveHost(computer);

    maybeAttemptCoordinationPair(computer);
}

QVector<NvComputer*> ComputerManager::getComputers()
{
    QReadLocker lock(&m_Lock);

    // Return a sorted host list
    auto hosts = QVector<NvComputer*>::fromList(m_KnownHosts.values());
    std::stable_sort(hosts.begin(), hosts.end(), [](const NvComputer* host1, const NvComputer* host2) {
        return host1->name.toLower() < host2->name.toLower();
    });
    return hosts;
}

class DeferredHostDeletionTask : public QRunnable
{
public:
    DeferredHostDeletionTask(ComputerManager* cm, NvComputer* computer)
        : m_Computer(computer),
          m_ComputerManager(cm) {}

    void run()
    {
        ComputerPollingEntry* pollingEntry;

        // Only do the minimum amount of work while holding the writer lock.
        // We must release it before calling saveHosts().
        {
            QWriteLocker lock(&m_ComputerManager->m_Lock);

            pollingEntry = m_ComputerManager->m_PollEntries.take(m_Computer->uuid);

            m_ComputerManager->m_KnownHosts.remove(m_Computer->uuid);
        }

        // Persist the new host list with this computer deleted
        m_ComputerManager->saveHosts();

        // Delete the polling entry first. This will stop all polling threads too.
        delete pollingEntry;

        // Delete cached box art
        BoxArtManager::deleteBoxArt(m_Computer);

        // Finally, delete the computer itself. This must be done
        // last because the polling thread might be using it.
        delete m_Computer;
    }

private:
    NvComputer* m_Computer;
    ComputerManager* m_ComputerManager;
};

void ComputerManager::deleteHost(NvComputer* computer)
{
    // Punt to a worker thread to avoid stalling the
    // UI while waiting for the polling thread to die
    QThreadPool::globalInstance()->start(new DeferredHostDeletionTask(this, computer));
}

void ComputerManager::renameHost(NvComputer* computer, QString name)
{
    {
        QWriteLocker lock(&computer->lock);

        computer->name = name;
        computer->hasCustomName = true;
    }

    // Notify the UI of the state change
    handleComputerStateChanged(computer);
}

void ComputerManager::clientSideAttributeUpdated(NvComputer* computer)
{
    // Notify the UI of the state change
    handleComputerStateChanged(computer);
}

void ComputerManager::handleAboutToQuit()
{
    QReadLocker lock(&m_Lock);

    // Interrupt polling threads immediately, so they
    // avoid making additional requests while quitting
    for (ComputerPollingEntry* entry : std::as_const(m_PollEntries)) {
        entry->interrupt();
    }
}

class PendingPairingTask : public QObject, public QRunnable
{
    Q_OBJECT

public:
    PendingPairingTask(ComputerManager* computerManager,
                       NvComputer* computer,
                       QString pin,
                       bool silentAutoPair = false,
                       bool allow409Retry = false)
        : m_ComputerManager(computerManager),
          m_Computer(computer),
          m_Pin(pin),
          m_SilentAutoPair(silentAutoPair),
          m_Allow409Retry(allow409Retry)
    {
        connect(this, &PendingPairingTask::pairingCompleted,
                computerManager, &ComputerManager::handlePairingTaskCompleted);
        connect(this, &PendingPairingTask::retryCoordinationPair,
                computerManager, [computerManager](NvComputer* computer, QString pin) {
            if (computer == nullptr) {
                return;
            }
            QString uuid;
            {
                QReadLocker cLock(&computer->lock);
                uuid = computer->uuid;
            }
            QString deviceId;
            {
                QReadLocker lock(&computerManager->m_Lock);
                if (!computerManager->m_CoordPairInProgress.contains(uuid)) {
                    return;
                }
                deviceId = computerManager->coordDeviceIdForComputer(computer);
            }
            if (!deviceId.isEmpty()) {
                computerManager->scheduleCoordinationPairRequest(uuid, deviceId, pin, 2500);
            }
        });
    }

signals:
    void pairingCompleted(NvComputer* computer, QString error, bool silentAutoPair);
    void retryCoordinationPair(NvComputer* computer, QString pin);

private:
    void run()
    {
        // Coordination pairing always uses a bounded timeout so an abandoned or stalled
        // handshake can never lock m_CoordPairInProgress indefinitely.
        const int getServerCertTimeoutMs = m_SilentAutoPair ? 90000 : (m_Allow409Retry ? 60000 : 0);
        const int maxAttempts = m_Allow409Retry ? 3 : 1;

        for (int attempt = 0; attempt < maxAttempts; ++attempt) {
            if (attempt > 0) {
                emit retryCoordinationPair(m_Computer, m_Pin);
            }
            NvPairingManager pairingManager(m_Computer);

            try {
               QSslCertificate pairedServerCert;
               NvPairingManager::PairState result = pairingManager.pair(
                   m_Computer->appVersion, m_Pin, pairedServerCert, getServerCertTimeoutMs);
               switch (result)
               {
               case NvPairingManager::PairState::PIN_WRONG:
                   emit pairingCompleted(m_Computer, tr("The PIN from the PC didn't match. Please try again."), m_SilentAutoPair);
                   return;
               case NvPairingManager::PairState::FAILED:
                   if (m_Computer->currentGameId != 0) {
                       emit pairingCompleted(m_Computer, tr("You cannot pair while a previous session is still running on the host PC. Quit any running games or reboot the host PC, then try pairing again."), m_SilentAutoPair);
                   }
                   else {
                       emit pairingCompleted(m_Computer, tr("Pairing failed. Please try again."), m_SilentAutoPair);
                   }
                   return;
               case NvPairingManager::PairState::ALREADY_IN_PROGRESS:
                   emit pairingCompleted(m_Computer, tr("Another pairing attempt is already in progress."), m_SilentAutoPair);
                   return;
               case NvPairingManager::PairState::PAIRED:
                   {
                       QWriteLocker lock(&m_Computer->lock);
                       m_Computer->serverCert = pairedServerCert;
                       m_Computer->pairState = NvComputer::PS_PAIRED;
                   }
                   // Persist the newly pinned server certificate for this host
                   m_ComputerManager->saveHost(m_Computer);

                   emit pairingCompleted(m_Computer, nullptr, m_SilentAutoPair);
                   return;
               }
            } catch (const GfeHttpResponseException& e) {
                if (e.getStatusCode() == 409) {
                    if (attempt + 1 < maxAttempts) {
                        qWarning() << "Received HTTP 409 from" << m_Computer->name
                                   << "; waiting 4s for host agent to evict stale pairing session and retrying once";
                        QThread::sleep(4);
                        continue;
                    }
                    emit pairingCompleted(
                        m_Computer,
                        tr("A pairing session with this host is already pending (Error 409). Wait a few seconds for automatic pairing to finish or try again shortly."),
                        m_SilentAutoPair);
                    return;
                }
                else {
                    emit pairingCompleted(m_Computer, tr("GeForce Experience returned error: %1").arg(e.toQString()), m_SilentAutoPair);
                    return;
                }
            } catch (const QtNetworkReplyException& e) {
                emit pairingCompleted(m_Computer, e.toQString(), m_SilentAutoPair);
                return;
            }
        }
    }

    ComputerManager* m_ComputerManager;
    NvComputer* m_Computer;
    QString m_Pin;
    bool m_SilentAutoPair;
    bool m_Allow409Retry;
};

void ComputerManager::handlePairingTaskCompleted(NvComputer* computer, QString error, bool silentAutoPair)
{
    bool notifyUi = !silentAutoPair;
    QString computerUuid;
    if (computer != nullptr) {
        QReadLocker cLock(&computer->lock);
        computerUuid = computer->uuid;
    }

    {
        QWriteLocker lock(&m_Lock);
        if (!computerUuid.isEmpty()) {
            m_CoordPairInProgress.remove(computerUuid);
            m_InFlightCoordPin.remove(computerUuid);
            m_InFlightCoordStartedMs.remove(computerUuid);
            if (m_InteractivePairWaiters.remove(computerUuid)) {
                notifyUi = true;
            }
        }
    }

    if (error.isEmpty()) {
        if (computer != nullptr) {
            // Immediately refresh UI so the padlock disappears without waiting for the next poll.
            emit computerStateChanged(computer);
        }
        emit pairingCompleted(computer, nullptr);
        return;
    }

    if (notifyUi) {
        emit pairingCompleted(computer, error);
    } else {
        qWarning() << "Background coordination auto-pair did not complete for"
                   << (computer != nullptr ? computer->name : QStringLiteral("<unknown>"))
                   << ":" << error;
    }
}

void ComputerManager::pairHost(NvComputer* computer, QString pin, bool silentAutoPair, bool allowCoord409Retry)
{
    if (computer == nullptr) {
        return;
    }

    QString uuid;
    {
        QReadLocker cLock(&computer->lock);
        uuid = computer->uuid;
    }

    QString coordDeviceIdForManualAutoPair;
    QString retriggerCoordDeviceId;
    QString retriggerCoordPin;
    bool attachedToInFlight = false;
    const qint64 nowMs = QDateTime::currentMSecsSinceEpoch();
    if (!silentAutoPair) {
        // If a pairing attempt (auto-pair or previous click) is ALREADY open on Sunshine for
        // this host, do not open a second colliding GET /pair (which causes Sunshine HTTP 409).
        // Attach the interactive dialog to the in-flight pairing attempt instead, and if it has
        // been waiting for >= 5s, re-queue its PIN with coord-server so the host agent can approve it.
        QWriteLocker lock(&m_Lock);
        if (m_CoordPairInProgress.contains(uuid)) {
            qInfo() << "Attaching interactive pair click to in-flight pairing attempt for" << computer->name;
            m_InteractivePairWaiters.insert(uuid);
            attachedToInFlight = true;
            if (m_Prefs->enableCoordination) {
                const qint64 startedMs = m_InFlightCoordStartedMs.value(uuid, 0);
                const QString existingPin = m_InFlightCoordPin.value(uuid);
                if (!existingPin.isEmpty() && (startedMs == 0 || (nowMs - startedMs) >= 5000)) {
                    retriggerCoordDeviceId = coordDeviceIdForComputer(computer);
                    retriggerCoordPin = existingPin;
                    m_InFlightCoordStartedMs.insert(uuid, nowMs);
                }
            }
        } else {
            m_CoordPairInProgress.insert(uuid);
            m_InFlightCoordPin.insert(uuid, pin);
            m_InFlightCoordStartedMs.insert(uuid, nowMs);
            if (m_Prefs->enableCoordination) {
                coordDeviceIdForManualAutoPair = coordDeviceIdForComputer(computer);
            }
        }
    } else {
        QWriteLocker lock(&m_Lock);
        m_InFlightCoordPin.insert(uuid, pin);
        m_InFlightCoordStartedMs.insert(uuid, nowMs);
    }

    if (attachedToInFlight) {
        if (!retriggerCoordDeviceId.isEmpty() && !retriggerCoordPin.isEmpty()) {
            qInfo() << "Re-queueing in-flight coordination pair request for" << computer->name;
            scheduleCoordinationPairRequest(uuid, retriggerCoordDeviceId, retriggerCoordPin, 100);
        }
        return;
    }

    const bool enable409Retry = allowCoord409Retry || !coordDeviceIdForManualAutoPair.isEmpty();

    // Punt to a worker thread to avoid stalling the
    // UI while waiting for pairing to complete
    PendingPairingTask* pairing = new PendingPairingTask(this, computer, pin, silentAutoPair, enable409Retry);
    QThreadPool::globalInstance()->start(pairing);

    // If the user clicked a locked coordination host manually (e.g. after an earlier auto-pair
    // timed out), also forward this exact PIN to the coordination server so the host's
    // machine-agent can approve it automatically without requiring manual PIN entry.
    if (!silentAutoPair && !coordDeviceIdForManualAutoPair.isEmpty()) {
        scheduleCoordinationPairRequest(uuid, coordDeviceIdForManualAutoPair, pin);
    }
}

class PendingQuitTask : public QObject, public QRunnable
{
    Q_OBJECT

public:
    PendingQuitTask(ComputerManager* computerManager, NvComputer* computer)
        : m_Computer(computer)
    {
        connect(this, &PendingQuitTask::quitAppFailed,
                computerManager, &ComputerManager::quitAppCompleted);
    }

signals:
    void quitAppFailed(QString error);

private:
    void run()
    {
        NvHTTP http(m_Computer);

        try {
            if (m_Computer->currentGameId != 0) {
                http.quitApp();
            }
        } catch (const GfeHttpResponseException& e) {
            {
                QWriteLocker lock(&m_Computer->lock);
                m_Computer->pendingQuit = false;
            }
            if (e.getStatusCode() == 599) {
                // 599 is a special code we make a custom message for
                emit quitAppFailed(tr("The running game wasn't started by this PC. "
                                      "You must quit the game on the host PC manually or use the device that originally started the game."));
            }
            else {
                emit quitAppFailed(e.toQString());
            }
        } catch (const QtNetworkReplyException& e) {
            {
                QWriteLocker lock(&m_Computer->lock);
                m_Computer->pendingQuit = false;
            }
            emit quitAppFailed(e.toQString());
        }
    }

    NvComputer* m_Computer;
};

void ComputerManager::quitRunningApp(NvComputer* computer)
{
    QWriteLocker lock(&computer->lock);
    computer->pendingQuit = true;

    PendingQuitTask* quit = new PendingQuitTask(this, computer);
    QThreadPool::globalInstance()->start(quit);
}

void ComputerManager::stopPollingAsync()
{
    QWriteLocker lock(&m_Lock);

    Q_ASSERT(m_PollingRef > 0);
    if (--m_PollingRef > 0) {
        return;
    }

    // Delete machines that haven't been resolved yet
    while (!m_PendingResolution.isEmpty()) {
        MdnsPendingComputer* computer = m_PendingResolution.first();
        computer->deleteLater();
        m_PendingResolution.removeFirst();
    }

    // Delete the browser and server to stop discovery and refresh polling
    delete m_MdnsBrowser;
    m_MdnsBrowser = nullptr;
    m_MdnsServer.reset();

    // Interrupt all threads, but don't wait for them to terminate
    for (ComputerPollingEntry* entry : std::as_const(m_PollEntries)) {
        entry->interrupt();
    }
}

void ComputerManager::addNewHostManually(QString address)
{
    QUrl url = QUrl::fromUserInput("moonlight://" + address);
    if (url.isValid() && !url.host().isEmpty() && url.scheme() == "moonlight") {
        // If there wasn't a port specified, use the default
        addNewHost(NvAddress(url.host(), url.port(DEFAULT_HTTP_PORT)), false);
    }
    else if (QHostAddress(address).protocol() == QAbstractSocket::IPv6Protocol) {
        // The user specified an IPv6 literal without URL escaping, so use the default port
        addNewHost(NvAddress(address, DEFAULT_HTTP_PORT), false);
    }
    else {
        emit computerAddCompleted(false, false);
    }
}

class PendingAddTask : public QObject, public QRunnable
{
    Q_OBJECT

public:
    PendingAddTask(ComputerManager* computerManager,
                   QString name,
                   NvAddress address,
                   NvAddress mdnsIpv6Address,
                   bool mdns,
                   bool coordSync = false,
                   QString coordDeviceId = QString(),
                   NvAddress fallbackLocalAddress = NvAddress())
        : m_ComputerManager(computerManager),
          m_Name(name),
          m_Address(address),
          m_MdnsIpv6Address(mdnsIpv6Address),
          m_Mdns(mdns),
          m_CoordSync(coordSync),
          m_CoordDeviceId(std::move(coordDeviceId)),
          m_FallbackLocalAddress(fallbackLocalAddress),
          m_AboutToQuit(false)
    {
        connect(this, &PendingAddTask::computerAddCompleted,
                computerManager, &ComputerManager::computerAddCompleted);
        connect(this, &PendingAddTask::computerStateChanged,
                computerManager, &ComputerManager::handleComputerStateChanged);
        connect(QCoreApplication::instance(), &QCoreApplication::aboutToQuit,
                this, &PendingAddTask::handleAboutToQuit);
    }

signals:
    void computerAddCompleted(QVariant success, QVariant detectedPortBlocking);

    void computerStateChanged(NvComputer* computer);

private:
    void handleAboutToQuit()
    {
        m_AboutToQuit = true;
    }

    QString fetchServerInfo(NvHTTP& http, bool suppressErrors = false)
    {
        QString serverInfo;

        // Do nothing if we're quitting
        if (m_AboutToQuit) {
            return QString();
        }

        try {
            // There's a race condition between GameStream servers reporting presence over
            // mDNS and the HTTPS server being ready to respond to our queries. To work
            // around this issue, we will issue the request again after a few seconds if
            // we see a ServiceUnavailableError error.
            try {
                serverInfo = http.getServerInfo(NvHTTP::NVLL_VERBOSE);
            } catch (const QtNetworkReplyException& e) {
                if (e.getError() == QNetworkReply::ServiceUnavailableError) {
                    qWarning() << "Retrying request in 5 seconds after ServiceUnavailableError";
                    QThread::sleep(5);
                    serverInfo = http.getServerInfo(NvHTTP::NVLL_VERBOSE);
                    qInfo() << "Retry successful";
                }
                else {
                    // Rethrow other errors
                    throw e;
                }
            }
            return serverInfo;
        } catch (...) {
            if (!m_Mdns && !m_CoordSync && !suppressErrors) {
                unsigned int portTestResult;

                if (m_ComputerManager->m_Prefs->detectNetworkBlocking) {
                    // We failed to connect to the specified PC. Let's test to make sure this network
                    // isn't blocking Moonlight, so we can tell the user about it.
                    portTestResult = LiTestClientConnectivity("qt.conntest.moonlight-stream.org", 443,
                                                              ML_PORT_FLAG_TCP_47984 | ML_PORT_FLAG_TCP_47989);
                }
                else {
                    portTestResult = 0;
                }

                emit computerAddCompleted(false, portTestResult != 0 && portTestResult != ML_TEST_RESULT_INCONCLUSIVE);
            }
            return QString();
        }
    }

    void run()
    {
        // Use the placeholder UID for the initial poll, then we'll switch to the real one if it's not GFE
        NvHTTP http(m_Address, 0, QSslCertificate(), false);

        if (m_Mdns) {
            if (m_MdnsIpv6Address.isNull()) {
                qInfo() << "Processing new PC" << m_Name << "from mDNS with local address" << m_Address.toString();
            }
            else {
                qInfo() << "Processing new PC" << m_Name << "from mDNS with local address" << m_Address.toString()
                        << "and IPv6 address" << m_MdnsIpv6Address.toString();
            }
        }
        else if (m_CoordSync) {
            qInfo() << "Processing PC" << m_Name << "at" << m_Address.toString() << "from coordination server";
        }
        else {
            qInfo() << "Processing new PC at" << m_Address.toString() << "from user";
        }

        // Perform initial serverinfo fetch over HTTP since we don't know which cert to use
        bool hasFallback = !m_MdnsIpv6Address.isNull() ||
                           (!m_FallbackLocalAddress.isNull() && m_FallbackLocalAddress != m_Address);
        QString serverInfo = fetchServerInfo(http, hasFallback);
        if (serverInfo.isEmpty() && !m_MdnsIpv6Address.isNull()) {
            // Retry using the global IPv6 address if the IPv4 or link-local IPv6 address fails
            http.setAddress(m_MdnsIpv6Address);
            serverInfo = fetchServerInfo(http, !m_FallbackLocalAddress.isNull());
        }
        if (serverInfo.isEmpty() && !m_FallbackLocalAddress.isNull() && m_FallbackLocalAddress != m_Address) {
            // Retry using the LAN local_ip reported by the coordination agent (handles LAN hairpin NAT)
            http.setAddress(m_FallbackLocalAddress);
            serverInfo = fetchServerInfo(http, false);
        }
        if (serverInfo.isEmpty()) {
            return;
        }

        // Create initial newComputer using HTTP serverinfo with no pinned cert
        NvComputer* newComputer = new NvComputer(http, serverInfo);
        http.setTrueUid(!newComputer->isNvidiaServerSoftware);
        if (newComputer->uuid.isEmpty()) {
            qWarning() << "Ignoring host with empty uniqueid at" << http.address().toString();
            delete newComputer;
            return;
        }
        if (m_Mdns || m_CoordSync) {
            const LocalMachineIdentity localId = detectLocalMachineIdentity();
            const QString localAddrStr = newComputer->localAddress.isNull() ? QString() : newComputer->localAddress.address();
            if (isLocalMachineEntry(localId,
                                    newComputer->uuid,
                                    http.address().address(),
                                    localAddrStr,
                                    newComputer->name,
                                    newComputer->macAddress)) {
                qInfo() << "Skipping local machine" << newComputer->name << "(" << newComputer->uuid << ") from host list";
                delete newComputer;
                return;
            }
        }
        if (!m_CoordDeviceId.isEmpty()) {
            newComputer->coordDeviceId = m_CoordDeviceId;
        }

        // Check if we have a record of this host UUID to pull the pinned cert
        NvComputer* existingComputer;
        {
            QReadLocker lock(&m_ComputerManager->m_Lock);
            existingComputer = m_ComputerManager->findKnownHostByUuidLocked(newComputer->uuid);
            if (existingComputer != nullptr) {
                http.setServerCert(existingComputer->serverCert);
            }
        }

        // Fetch serverinfo again over HTTPS with the pinned cert
        if (existingComputer != nullptr) {
            Q_ASSERT(http.httpsPort() != 0);
            serverInfo = fetchServerInfo(http);
            if (serverInfo.isEmpty()) {
                delete newComputer;
                return;
            }

            // Update the polled computer with the HTTPS information
            NvComputer httpsComputer(http, serverInfo);
            httpsComputer.coordDeviceId = newComputer->coordDeviceId;
            newComputer->update(httpsComputer);
        }

        // Update addresses depending on the context
        if (m_Mdns) {
            // Only update local address if we actually reached the PC via this address.
            // If we reached it via the IPv6 address after the local address failed,
            // don't store the non-working local address.
            if (http.address() == m_Address) {
                newComputer->localAddress = m_Address;
            }

            // Get the WAN IP address using STUN if we're on mDNS over IPv4
            if (QHostAddress(newComputer->localAddress.address()).protocol() == QAbstractSocket::IPv4Protocol) {
                quint32 addr;
                int err = LiFindExternalAddressIP4("stun.moonlight-stream.org", 3478, &addr);
                if (err == 0) {
                    newComputer->setRemoteAddress(QHostAddress(qFromBigEndian(addr)));
                }
                else {
                    qWarning() << "STUN failed to get WAN address:" << err;
                }
            }

            if (!m_MdnsIpv6Address.isNull()) {
                Q_ASSERT(QHostAddress(m_MdnsIpv6Address.address()).protocol() == QAbstractSocket::IPv6Protocol);
                newComputer->ipv6Address = m_MdnsIpv6Address;
            }
        }
        else {
            newComputer->manualAddress = m_Address;
            if (!m_FallbackLocalAddress.isNull() && newComputer->localAddress.isNull()) {
                newComputer->localAddress = m_FallbackLocalAddress;
            }
        }

        QHostAddress hostAddress(m_Address.address());
        bool addressIsSiteLocalV4 =
                hostAddress.isInSubnet(QHostAddress("10.0.0.0"), 8) ||
                hostAddress.isInSubnet(QHostAddress("172.16.0.0"), 12) ||
                hostAddress.isInSubnet(QHostAddress("192.168.0.0"), 16);

        NvComputer* replacedStaleComputer = nullptr;
        ComputerPollingEntry* replacedPollingEntry = nullptr;

        {
            // Check if this PC already exists using opportunistic read lock
            m_ComputerManager->m_Lock.lockForRead();
            NvComputer* existingComputer = m_ComputerManager->findKnownHostByUuidLocked(newComputer->uuid);

            // If it doesn't already exist, convert to a write lock in preparation for updating.
            if (existingComputer == nullptr) {
                m_ComputerManager->m_Lock.unlock();
                m_ComputerManager->m_Lock.lockForWrite();

                // Re-check after upgrading lock
                existingComputer = m_ComputerManager->findKnownHostByUuidLocked(newComputer->uuid);
            }

            if (existingComputer != nullptr) {
                // Fold it into the existing PC
                bool changed = existingComputer->update(*newComputer);
                delete newComputer;

                // Drop the lock before notifying
                m_ComputerManager->m_Lock.unlock();

                // For non-mDNS manual adds, let them know it succeeded
                if (!m_Mdns && !m_CoordSync) {
                    emit computerAddCompleted(true, false);
                }

                // Tell our client if something changed
                if (changed) {
                    qInfo() << existingComputer->name << "is now at" << existingComputer->activeAddress.toString();
                    emit computerStateChanged(existingComputer);
                }
            }
            else {
                // Deduplicate against any stale/replaced entry representing the same physical machine
                // (e.g. same coordDeviceId, same non-empty MAC address, or same host:port whose Sunshine UUID changed).
                replacedStaleComputer = m_ComputerManager->findDuplicateHostLocked(newComputer, m_CoordDeviceId);
                if (replacedStaleComputer != nullptr) {
                    qInfo() << "Replacing duplicate/stale host" << replacedStaleComputer->name
                            << "(" << replacedStaleComputer->uuid << ") with"
                            << newComputer->name << "(" << newComputer->uuid << ")";
                    if (replacedStaleComputer->hasCustomName) {
                        newComputer->name = replacedStaleComputer->name;
                        newComputer->hasCustomName = true;
                    }
                    if (newComputer->coordDeviceId.isEmpty() && !replacedStaleComputer->coordDeviceId.isEmpty()) {
                        newComputer->coordDeviceId = replacedStaleComputer->coordDeviceId;
                    }
                    m_ComputerManager->removeKnownHostLocked(replacedStaleComputer, &replacedPollingEntry);
                }

                // Store this in our active sets
                m_ComputerManager->m_KnownHosts[newComputer->uuid] = newComputer;

                // Start polling if enabled (write lock required)
                m_ComputerManager->startPollingComputer(newComputer);

                // Drop the lock before notifying
                m_ComputerManager->m_Lock.unlock();

                // If this wasn't added via mDNS but it is a RFC 1918 IPv4 address and not a VPN,
                // go ahead and do the STUN request now to populate an external address.
                if (!m_Mdns && addressIsSiteLocalV4 && newComputer->getActiveAddressReachability() != NvComputer::RI_VPN) {
                    quint32 addr;
                    int err = LiFindExternalAddressIP4("stun.moonlight-stream.org", 3478, &addr);
                    if (err == 0) {
                        newComputer->setRemoteAddress(QHostAddress(qFromBigEndian(addr)));
                    }
                    else {
                        qWarning() << "STUN failed to get WAN address:" << err;
                    }
                }

                // For non-mDNS manual adds, let them know it succeeded
                if (!m_Mdns && !m_CoordSync) {
                    emit computerAddCompleted(true, false);
                }

                // Tell our client about this new PC
                emit computerStateChanged(newComputer);
            }
        }

        // Safely clean up any replaced stale host outside m_Lock
        if (replacedStaleComputer != nullptr) {
            m_ComputerManager->saveHosts();
            delete replacedPollingEntry;
            BoxArtManager::deleteBoxArt(replacedStaleComputer);
            delete replacedStaleComputer;
        }
    }

    ComputerManager* m_ComputerManager;
    QString m_Name;
    NvAddress m_Address;
    NvAddress m_MdnsIpv6Address;
    bool m_Mdns;
    bool m_CoordSync;
    QString m_CoordDeviceId;
    NvAddress m_FallbackLocalAddress;
    bool m_AboutToQuit;
};

void ComputerManager::addNewHost(NvAddress address,
                                 bool mdns,
                                 QString name,
                                 NvAddress mdnsIpv6Address,
                                 bool coordSync,
                                 QString coordDeviceId,
                                 NvAddress fallbackLocalAddress)
{
    // Punt to a worker thread to avoid stalling the
    // UI while waiting for serverinfo query to complete
    PendingAddTask* addTask = new PendingAddTask(
        this, name, address, mdnsIpv6Address, mdns, coordSync, std::move(coordDeviceId), fallbackLocalAddress);
    QThreadPool::globalInstance()->start(addTask);
}

static bool coordinationLogin(QNetworkAccessManager& nam,
                              const QString& serverUrl,
                              const QString& email,
                              const QString& password,
                              QString& authToken,
                              QString& errorText)
{
    QNetworkRequest request(QUrl(serverUrl + "/v1/auth/login"));
    request.setHeader(QNetworkRequest::ContentTypeHeader, "application/json");

    QJsonObject payload{
        {"email", email},
        {"password", password},
    };

    QNetworkReply* reply = nam.post(request, QJsonDocument(payload).toJson(QJsonDocument::Compact));
    QEventLoop waitLoop;
    QObject::connect(reply, &QNetworkReply::finished, &waitLoop, &QEventLoop::quit);
    waitLoop.exec();

    QByteArray body = reply->readAll();
    if (reply->error() != QNetworkReply::NoError) {
        errorText = QCoreApplication::translate("ComputerManager", "Coordination login failed: %1")
                        .arg(reply->errorString());
        reply->deleteLater();
        return false;
    }

    const int statusCode = reply->attribute(QNetworkRequest::HttpStatusCodeAttribute).toInt();
    reply->deleteLater();
    if (statusCode != 200) {
        errorText = QCoreApplication::translate("ComputerManager", "Coordination login failed with HTTP %1: %2")
                        .arg(statusCode)
                        .arg(QString::fromUtf8(body));
        return false;
    }

    QJsonParseError parseError;
    QJsonDocument doc = QJsonDocument::fromJson(body, &parseError);
    if (parseError.error != QJsonParseError::NoError || !doc.isObject()) {
        errorText = QCoreApplication::translate("ComputerManager", "Coordination login returned invalid JSON");
        return false;
    }

    authToken = doc.object().value("token").toString();
    if (authToken.isEmpty()) {
        errorText = QCoreApplication::translate("ComputerManager", "Coordination login did not return a token");
        return false;
    }

    return true;
}

class PendingCoordSyncTask : public QObject, public QRunnable
{
    Q_OBJECT

public:
    PendingCoordSyncTask(QString serverUrl, QString email, QString password, QString cachedToken)
        : m_ServerUrl(std::move(serverUrl)),
          m_Email(std::move(email)),
          m_Password(std::move(password)),
          m_CachedToken(std::move(cachedToken))
    {
    }

signals:
    void coordHostDiscovered(QString name,
                             QString host,
                             quint16 port,
                             QString deviceId,
                             QString localIp,
                             QString sunshineUuid);
    void coordSyncCompleted(QString error, QString authToken, QStringList activeDeviceIds);

private:
    void run() override
    {
        QNetworkAccessManager nam;
        QString authToken = m_CachedToken;
        QString errorText;

        auto fetchDevices = [&](const QString& token, int& outStatus, QByteArray& outBody, QString& outNetErr) -> bool {
            QNetworkRequest request(QUrl(m_ServerUrl + "/v1/devices"));
            request.setRawHeader("Authorization", QString("Bearer %1").arg(token).toUtf8());
            request.setHeader(QNetworkRequest::ContentTypeHeader, "application/json");

            QNetworkReply* reply = nam.get(request);
            QEventLoop waitLoop;
            connect(reply, &QNetworkReply::finished, &waitLoop, &QEventLoop::quit);
            waitLoop.exec();

            outStatus = reply->attribute(QNetworkRequest::HttpStatusCodeAttribute).toInt();
            outBody = reply->readAll();
            const bool ok = reply->error() == QNetworkReply::NoError && outStatus == 200;
            if (!ok) {
                outNetErr = reply->errorString();
            }
            reply->deleteLater();
            return ok;
        };

        if (authToken.isEmpty()) {
            if (!coordinationLogin(nam, m_ServerUrl, m_Email, m_Password, authToken, errorText)) {
                emit coordSyncCompleted(errorText, QString(), QStringList());
                return;
            }
        }

        int statusCode = 0;
        QByteArray body;
        QString netErr;
        bool fetched = fetchDevices(authToken, statusCode, body, netErr);
        if (!fetched && statusCode == 401) {
            // Cached token expired or was revoked; re-authenticate once.
            authToken.clear();
            if (!coordinationLogin(nam, m_ServerUrl, m_Email, m_Password, authToken, errorText)) {
                emit coordSyncCompleted(errorText, QString(), QStringList());
                return;
            }
            fetched = fetchDevices(authToken, statusCode, body, netErr);
        }

        if (!fetched) {
            emit coordSyncCompleted(tr("Coordination sync failed: %1").arg(netErr), authToken, QStringList());
            return;
        }

        QJsonParseError parseError;
        QJsonDocument doc = QJsonDocument::fromJson(body, &parseError);
        if (parseError.error != QJsonParseError::NoError || !doc.isArray()) {
            emit coordSyncCompleted(tr("Coordination sync returned invalid JSON"), authToken, QStringList());
            return;
        }

        const QJsonArray devices = doc.array();
        const LocalMachineIdentity localId = detectLocalMachineIdentity();
        QSet<QString> seenDeviceIds;
        QSet<QString> seenHostKeys;
        QSet<QString> seenSunshineUuids;
        QStringList activeDeviceIds;

        for (const QJsonValue& value : devices) {
            if (!value.isObject()) {
                continue;
            }

            QJsonObject obj = value.toObject();
            const QString role = obj.value("role").toString();
            if (role == "moonlight_client") {
                continue;
            }

            const QString sunshineUrl = obj.value("sunshine_url").toString().trimmed();
            const QString deviceId = obj.value("id").toString().trimmed();
            const QString deviceName = obj.value("device_name").toString().trimmed();
            const QString hardwareName = obj.value("hardware_name").toString().trimmed();
            const QString localIp = obj.value("local_ip").toString().trimmed();
            const QString sunshineUuid = obj.value("sunshine_uuid").toString().trimmed();
            if (sunshineUrl.isEmpty() || deviceId.isEmpty()) {
                continue;
            }

            QUrl parsed = QUrl::fromUserInput(sunshineUrl);
            if (!parsed.isValid() || parsed.host().isEmpty()) {
                continue;
            }

            if (isLocalMachineEntry(localId, sunshineUuid, parsed.host(), localIp, hardwareName, QByteArray())) {
                qInfo() << "Hiding local machine from coordination device list:" << deviceName;
                continue;
            }

            const quint16 port = static_cast<quint16>(parsed.port(DEFAULT_HTTP_PORT));
            const QString hostKey = parsed.host().trimmed().toLower() + ":" + QString::number(port);
            const QString uuidKey = sunshineUuid.toLower();

            if (seenDeviceIds.contains(deviceId)) {
                continue;
            }
            if (!uuidKey.isEmpty() && seenSunshineUuids.contains(uuidKey)) {
                continue;
            }
            if (seenHostKeys.contains(hostKey)) {
                continue;
            }

            seenDeviceIds.insert(deviceId);
            seenHostKeys.insert(hostKey);
            if (!uuidKey.isEmpty()) {
                seenSunshineUuids.insert(uuidKey);
            }
            activeDeviceIds.append(deviceId);

            emit coordHostDiscovered(deviceName, parsed.host(), port, deviceId, localIp, sunshineUuid);
        }

        emit coordSyncCompleted(QString(), authToken, activeDeviceIds);
    }

    QString m_ServerUrl;
    QString m_Email;
    QString m_Password;
    QString m_CachedToken;
};

class PendingCoordPairTask : public QObject, public QRunnable
{
    Q_OBJECT

public:
    PendingCoordPairTask(QString serverUrl,
                         QString email,
                         QString password,
                         QString cachedToken,
                         QString targetDeviceId,
                         QString clientName,
                         QString pin)
        : m_ServerUrl(std::move(serverUrl)),
          m_Email(std::move(email)),
          m_Password(std::move(password)),
          m_CachedToken(std::move(cachedToken)),
          m_TargetDeviceId(std::move(targetDeviceId)),
          m_ClientName(std::move(clientName)),
          m_Pin(std::move(pin))
    {
    }

signals:
    void pairRequestQueued(QString error, QString authToken);

private:
    void run() override
    {
        QNetworkAccessManager nam;
        QString authToken = m_CachedToken;
        QString errorText;

        auto postPair = [&](const QString& token, int& outStatus, QByteArray& outBody, QString& outNetErr) -> bool {
            QNetworkRequest request(QUrl(m_ServerUrl + "/v1/pair/request"));
            request.setRawHeader("Authorization", QString("Bearer %1").arg(token).toUtf8());
            request.setHeader(QNetworkRequest::ContentTypeHeader, "application/json");

            QJsonObject payload{
                {"target_device_id", m_TargetDeviceId},
                {"client_device_name", m_ClientName},
                {"client_pin", m_Pin},
            };

            QNetworkReply* reply = nam.post(request, QJsonDocument(payload).toJson(QJsonDocument::Compact));
            QEventLoop waitLoop;
            connect(reply, &QNetworkReply::finished, &waitLoop, &QEventLoop::quit);
            waitLoop.exec();

            outStatus = reply->attribute(QNetworkRequest::HttpStatusCodeAttribute).toInt();
            outBody = reply->readAll();
            const bool ok = reply->error() == QNetworkReply::NoError && outStatus == 201;
            if (!ok) {
                outNetErr = reply->errorString();
            }
            reply->deleteLater();
            return ok;
        };

        if (authToken.isEmpty()) {
            if (!coordinationLogin(nam, m_ServerUrl, m_Email, m_Password, authToken, errorText)) {
                emit pairRequestQueued(errorText, QString());
                return;
            }
        }

        int statusCode = 0;
        QByteArray body;
        QString netErr;
        bool queued = postPair(authToken, statusCode, body, netErr);
        if (!queued && statusCode == 401) {
            authToken.clear();
            if (!coordinationLogin(nam, m_ServerUrl, m_Email, m_Password, authToken, errorText)) {
                emit pairRequestQueued(errorText, QString());
                return;
            }
            queued = postPair(authToken, statusCode, body, netErr);
        }

        if (!queued) {
            if (statusCode != 0 && statusCode != 201) {
                emit pairRequestQueued(tr("Coordination pair request failed with HTTP %1: %2")
                                       .arg(statusCode)
                                       .arg(QString::fromUtf8(body)),
                                       authToken);
            } else {
                emit pairRequestQueued(tr("Coordination pair request failed: %1").arg(netErr), authToken);
            }
            return;
        }

        emit pairRequestQueued(QString(), authToken);
    }

    QString m_ServerUrl;
    QString m_Email;
    QString m_Password;
    QString m_CachedToken;
    QString m_TargetDeviceId;
    QString m_ClientName;
    QString m_Pin;
};

QString ComputerManager::coordHostKey(const QString& host, quint16 port)
{
    return host.trimmed().toLower() + ":" + QString::number(port);
}

QString ComputerManager::normalizedUuidKey(const QString& uuid)
{
    return uuid.trimmed().toLower();
}

NvComputer* ComputerManager::findKnownHostByUuidLocked(const QString& uuid) const
{
    const QString target = normalizedUuidKey(uuid);
    if (target.isEmpty()) {
        return nullptr;
    }
    if (NvComputer* exact = m_KnownHosts.value(uuid, nullptr)) {
        return exact;
    }
    for (NvComputer* computer : std::as_const(m_KnownHosts)) {
        if (normalizedUuidKey(computer->uuid) == target) {
            return computer;
        }
    }
    return nullptr;
}

static bool computersShareAddress(const NvComputer* a, const NvComputer* b)
{
    const QVector<NvAddress> aAddrs = a->uniqueAddresses();
    const QVector<NvAddress> bAddrs = b->uniqueAddresses();
    for (const NvAddress& x : aAddrs) {
        if (x.isNull()) {
            continue;
        }
        for (const NvAddress& y : bAddrs) {
            if (y.isNull()) {
                continue;
            }
            if (x.port() == y.port() && x.address().compare(y.address(), Qt::CaseInsensitive) == 0) {
                return true;
            }
        }
    }
    return false;
}

static quint16 primaryHttpPort(const NvComputer* c)
{
    if (!c->activeAddress.isNull()) return c->activeAddress.port();
    if (!c->manualAddress.isNull()) return c->manualAddress.port();
    if (!c->localAddress.isNull()) return c->localAddress.port();
    return DEFAULT_HTTP_PORT;
}

NvComputer* ComputerManager::findDuplicateHostLocked(const NvComputer* candidate,
                                                     const QString& coordDeviceId) const
{
    const QString candidateUuid = normalizedUuidKey(candidate->uuid);
    const QString targetCoordId = !coordDeviceId.isEmpty() ? coordDeviceId : candidate->coordDeviceId;
    const quint16 candidatePort = primaryHttpPort(candidate);

    for (NvComputer* existing : std::as_const(m_KnownHosts)) {
        if (normalizedUuidKey(existing->uuid) == candidateUuid) {
            continue;
        }

        // 1. Same coordination device ID with a changed Sunshine UUID (e.g. Sunshine reinstall/reset).
        if (!targetCoordId.isEmpty() && existing->coordDeviceId == targetCoordId) {
            return existing;
        }

        // 2. Same non-empty hardware MAC address on the same Sunshine HTTP base port.
        if (!candidate->macAddress.isEmpty() &&
            !existing->macAddress.isEmpty() &&
            candidate->macAddress == existing->macAddress &&
            primaryHttpPort(existing) == candidatePort) {
            return existing;
        }

        // 3. Same host:port address where the old entry has a different UUID.
        if (computersShareAddress(existing, candidate)) {
            return existing;
        }
    }

    return nullptr;
}

void ComputerManager::removeKnownHostLocked(NvComputer* computer,
                                            ComputerPollingEntry** outPollingEntry)
{
    *outPollingEntry = m_PollEntries.take(computer->uuid);
    m_KnownHosts.remove(computer->uuid);
    m_CoordPairInProgress.remove(computer->uuid);
    m_InFlightCoordPin.remove(computer->uuid);
    m_InFlightCoordStartedMs.remove(computer->uuid);
    m_InteractivePairWaiters.remove(computer->uuid);
    m_CoordPairLastAttemptMs.remove(computer->uuid);
}

bool ComputerManager::deduplicateLoadedHosts()
{
    // Clean up any pre-existing duplicates or local self-host entries persisted in QSettings.
    const LocalMachineIdentity localId = detectLocalMachineIdentity();
    QList<NvComputer*> hosts = m_KnownHosts.values();
    QSet<NvComputer*> toRemove;

    for (NvComputer* host : std::as_const(hosts)) {
        if (isLocalComputer(localId, host)) {
            qInfo() << "Removing local machine from saved Moonlight hosts:" << host->name << "(" << host->uuid << ")";
            toRemove.insert(host);
        }
    }

    for (int i = 0; i < hosts.size(); ++i) {
        NvComputer* a = hosts[i];
        if (toRemove.contains(a)) continue;

        for (int j = i + 1; j < hosts.size(); ++j) {
            NvComputer* b = hosts[j];
            if (toRemove.contains(b)) continue;

            const bool sameCoord = !a->coordDeviceId.isEmpty() && a->coordDeviceId == b->coordDeviceId;
            const bool sameMac = !a->macAddress.isEmpty() && a->macAddress == b->macAddress &&
                                 primaryHttpPort(a) == primaryHttpPort(b);
            const bool sameAddr = !a->manualAddress.isNull() && !b->manualAddress.isNull() &&
                                  a->manualAddress.port() == b->manualAddress.port() &&
                                  a->manualAddress.address().compare(b->manualAddress.address(), Qt::CaseInsensitive) == 0;
            if (!sameCoord && !sameMac && !sameAddr) {
                continue;
            }

            // Prefer the host that has a pinned serverCert, then coordDeviceId.
            const int scoreA = (!a->serverCert.isNull() ? 2 : 0) + (!a->coordDeviceId.isEmpty() ? 1 : 0);
            const int scoreB = (!b->serverCert.isNull() ? 2 : 0) + (!b->coordDeviceId.isEmpty() ? 1 : 0);
            NvComputer* drop = (scoreB > scoreA) ? a : b;
            NvComputer* keep = (drop == a) ? b : a;

            if (keep->coordDeviceId.isEmpty() && !drop->coordDeviceId.isEmpty()) {
                keep->coordDeviceId = drop->coordDeviceId;
            }
            toRemove.insert(drop);
            if (drop == a) {
                break;
            }
        }
    }

    for (NvComputer* drop : std::as_const(toRemove)) {
        m_KnownHosts.remove(drop->uuid);
        m_LastSerializedHosts.remove(drop->uuid);
        delete drop;
    }

    return !toRemove.isEmpty();
}

QString ComputerManager::coordDeviceIdForComputer(const NvComputer* computer) const
{
    QReadLocker computerLock(&computer->lock);
    if (!computer->coordDeviceId.isEmpty()) {
        return computer->coordDeviceId;
    }

    const QString uuidKey = normalizedUuidKey(computer->uuid);
    if (!uuidKey.isEmpty() && m_CoordUuidToDeviceId.contains(uuidKey)) {
        return m_CoordUuidToDeviceId.value(uuidKey);
    }

    const QVector<NvAddress> candidates = {
        computer->activeAddress,
        computer->manualAddress,
        computer->localAddress,
        computer->remoteAddress,
        computer->ipv6Address,
    };

    for (const NvAddress& address : candidates) {
        if (address.isNull()) {
            continue;
        }

        const QString key = coordHostKey(address.address(), address.port());
        if (m_CoordHostToDeviceId.contains(key)) {
            return m_CoordHostToDeviceId.value(key);
        }
    }

    return QString();
}

void ComputerManager::syncCoordinationHosts()
{
    const QString serverUrl = m_Prefs->coordinationServerUrl.trimmed().remove(QRegularExpression("/+$"));
    const QString email = m_Prefs->coordinationEmail.trimmed();
    const QString password = m_Prefs->coordinationPassword;

    if (!m_Prefs->enableCoordination || serverUrl.isEmpty() || email.isEmpty() || password.isEmpty()) {
        emit coordinationSyncCompleted(tr("Coordination server URL, email, and password are required"));
        return;
    }

    const QString cacheKey = serverUrl.toLower() + "|" + email.toLower();
    QString cachedToken;
    {
        QWriteLocker lock(&m_Lock);
        if (m_CoordSyncInProgress) {
            return;
        }
        m_CoordSyncInProgress = true;
        if (m_CoordAuthCacheKey == cacheKey) {
            cachedToken = m_CoordAuthToken;
        } else {
            m_CoordAuthToken.clear();
            m_CoordAuthCacheKey = cacheKey;
        }
    }

    PendingCoordSyncTask* task = new PendingCoordSyncTask(serverUrl, email, password, cachedToken);
    connect(task, &PendingCoordSyncTask::coordHostDiscovered, this,
            [this](QString name,
                   QString host,
                   quint16 port,
                   QString deviceId,
                   QString localIp,
                   QString sunshineUuid) {
        NvAddress manualAddr(host, port);
        NvAddress fallbackLocalAddr;
        if (!localIp.isEmpty() && localIp.compare(host, Qt::CaseInsensitive) != 0) {
            fallbackLocalAddr = NvAddress(localIp, port);
        }

        NvComputer* linkedExisting = nullptr;
        {
            QWriteLocker lock(&m_Lock);
            m_CoordHostToDeviceId.insert(coordHostKey(host, port), deviceId);
            if (!fallbackLocalAddr.isNull()) {
                m_CoordHostToDeviceId.insert(coordHostKey(localIp, port), deviceId);
            }
            if (!sunshineUuid.isEmpty()) {
                m_CoordUuidToDeviceId.insert(normalizedUuidKey(sunshineUuid), deviceId);
                linkedExisting = findKnownHostByUuidLocked(sunshineUuid);
            }

            if (linkedExisting != nullptr) {
                QWriteLocker cLock(&linkedExisting->lock);
                linkedExisting->coordDeviceId = deviceId;
                if (linkedExisting->manualAddress.isNull()) {
                    linkedExisting->manualAddress = manualAddr;
                }
                if (linkedExisting->localAddress.isNull() && !fallbackLocalAddr.isNull()) {
                    linkedExisting->localAddress = fallbackLocalAddr;
                }
            }
        }

        bool alreadyOnlineAndPaired = false;
        if (linkedExisting != nullptr) {
            {
                QReadLocker cLock(&linkedExisting->lock);
                alreadyOnlineAndPaired = linkedExisting->state == NvComputer::CS_ONLINE &&
                                         linkedExisting->pairState == NvComputer::PS_PAIRED;
            }
            saveHost(linkedExisting);
            if (!alreadyOnlineAndPaired) {
                maybeAttemptCoordinationPair(linkedExisting);
            }
        }

        if (!alreadyOnlineAndPaired) {
            addNewHost(manualAddr, false, name, NvAddress(), true, deviceId, fallbackLocalAddr);
        }
    });
    connect(task, &PendingCoordSyncTask::coordSyncCompleted, this,
            [this, cacheKey](QString error, QString authToken, QStringList activeDeviceIds) {
        QList<NvComputer*> removedHosts;
        QList<ComputerPollingEntry*> removedPollEntries;

        {
            QWriteLocker lock(&m_Lock);
            m_CoordSyncInProgress = false;
            if (!authToken.isEmpty() && m_CoordAuthCacheKey == cacheKey) {
                m_CoordAuthToken = authToken;
            }

            // On a clean sync, prune any coordination-originated host that no longer exists on coord-server.
            if (error.isEmpty()) {
                const QSet<QString> activeSet(activeDeviceIds.begin(), activeDeviceIds.end());
                const QList<NvComputer*> known = m_KnownHosts.values();
                for (NvComputer* c : known) {
                    if (!c->coordDeviceId.isEmpty() && !activeSet.contains(c->coordDeviceId)) {
                        ComputerPollingEntry* pollEntry = nullptr;
                        removeKnownHostLocked(c, &pollEntry);
                        removedHosts.append(c);
                        if (pollEntry != nullptr) {
                            removedPollEntries.append(pollEntry);
                        }
                    }
                }
            }
        }

        if (!removedHosts.isEmpty()) {
            saveHosts();
            for (ComputerPollingEntry* entry : std::as_const(removedPollEntries)) {
                delete entry;
            }
            for (NvComputer* c : std::as_const(removedHosts)) {
                BoxArtManager::deleteBoxArt(c);
                delete c;
            }
            // Refresh ComputerModel so removed hosts disappear immediately from PcView.
            emit computerListChanged();
        }

        emit coordinationSyncCompleted(error);
    });
    QThreadPool::globalInstance()->start(task);
}

void ComputerManager::scheduleCoordinationPairRequest(const QString& computerUuid,
                                                      const QString& deviceId,
                                                      const QString& pin,
                                                      int delayMs)
{
    const QString serverUrl = m_Prefs->coordinationServerUrl.trimmed().remove(QRegularExpression("/+$"));
    const QString email = m_Prefs->coordinationEmail.trimmed();
    const QString password = m_Prefs->coordinationPassword;
    if (serverUrl.isEmpty() || email.isEmpty() || password.isEmpty() || deviceId.isEmpty()) {
        return;
    }

    const QString cacheKey = serverUrl.toLower() + "|" + email.toLower();
    QString cachedToken;
    {
        QReadLocker lock(&m_Lock);
        if (m_CoordAuthCacheKey == cacheKey) {
            cachedToken = m_CoordAuthToken;
        }
    }

    QString clientName = m_Prefs->coordinationClientName.trimmed();
    if (clientName.isEmpty()) {
        clientName = QHostInfo::localHostName();
    }

    QTimer::singleShot(delayMs, this, [this, computerUuid, serverUrl, email, password, cachedToken, deviceId, clientName, pin, cacheKey]() {
        {
            QReadLocker lock(&m_Lock);
            if (!m_CoordPairInProgress.contains(computerUuid) || findKnownHostByUuidLocked(computerUuid) == nullptr) {
                return;
            }
        }

        PendingCoordPairTask* task = new PendingCoordPairTask(
            serverUrl, email, password, cachedToken, deviceId, clientName, pin);
        connect(task, &PendingCoordPairTask::pairRequestQueued, this,
                [this, computerUuid, cacheKey](QString error, QString authToken) {
            if (!authToken.isEmpty()) {
                QWriteLocker lock(&m_Lock);
                if (m_CoordAuthCacheKey == cacheKey) {
                    m_CoordAuthToken = authToken;
                }
            }
            if (!error.isEmpty()) {
                qWarning() << "Failed to queue coordination pair request for" << computerUuid << ":" << error;
            } else {
                qInfo() << "Queued coordination pair request for" << computerUuid;
            }
        });
        QThreadPool::globalInstance()->start(task);
    });
}

void ComputerManager::maybeAttemptCoordinationPair(NvComputer* computer)
{
    if (!m_Prefs->enableCoordination || computer == nullptr) {
        return;
    }

    QString computerUuid;
    bool online = false;
    bool paired = false;
    {
        QReadLocker lock(&computer->lock);
        computerUuid = computer->uuid;
        online = computer->state == NvComputer::CS_ONLINE;
        paired = computer->pairState == NvComputer::PS_PAIRED;
    }

    if (!online || paired) {
        return;
    }

    const QString serverUrl = m_Prefs->coordinationServerUrl.trimmed().remove(QRegularExpression("/+$"));
    const QString email = m_Prefs->coordinationEmail.trimmed();
    const QString password = m_Prefs->coordinationPassword;
    if (serverUrl.isEmpty() || email.isEmpty() || password.isEmpty()) {
        return;
    }

    const LocalMachineIdentity localId = detectLocalMachineIdentity();
    if (isLocalComputer(localId, computer)) {
        return;
    }

    QString deviceId;
    const qint64 nowMs = QDateTime::currentMSecsSinceEpoch();
    {
        QWriteLocker lock(&m_Lock);
        if (m_CoordPairInProgress.contains(computerUuid)) {
            return;
        }

        const qint64 lastAttemptMs = m_CoordPairLastAttemptMs.value(computerUuid, 0);
        if (lastAttemptMs > 0 && (nowMs - lastAttemptMs) < 120000) {
            return;
        }

        deviceId = coordDeviceIdForComputer(computer);
        if (deviceId.isEmpty()) {
            return;
        }

        m_CoordPairInProgress.insert(computerUuid);
        m_CoordPairLastAttemptMs.insert(computerUuid, nowMs);
    }

    const QString pin = generatePinString();

    // Start GET /pair?phrase=getservercert on Sunshine FIRST so Sunshine registers our
    // pending pairing session BEFORE the host machine-agent receives /v1/pair/pending
    // and submits the PIN via Sunshine's /api/pin endpoint.
    pairHost(computer, pin, true, true);
    scheduleCoordinationPairRequest(computerUuid, deviceId, pin);
}

QString ComputerManager::generatePinString()
{
    return QString::asprintf("%04u", QRandomGenerator::system()->bounded(10000));
}

#include "computermanager.moc"
