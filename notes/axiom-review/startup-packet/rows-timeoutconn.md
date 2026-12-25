# p2-su-timeoutconn 427f6b5c60c: the 12 rows this branch alone moves (2026-12-25)

Against the merge of its two parents (serve-fix c2e9bf156c6, listenconfig d9572caf7d9), old Perennial pin. No axiom's text changes, no row is new or gone.
Cause of all 12: they reach the translated `client/pkg/v3/transport`, where the fork's 886590a69 changes `timeoutConn` (and `Read`) and `rwTimeoutListener.Accept`.
The landing records its own gates' values, not these.

| Row | Before | After |
|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 5407907468460818827 | 6547286039901236603 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 5801598003230379443 | 11175783535873863311 |
| `EtcdServer.monitorClusterVersions.implOk` | 843347147826550181 | 13069785334278132361 |
| `EtcdServer.monitorStorageVersion.implOk` | 168889729500471909 | 10073004661538687749 |
| `bootstrap.wp_proofOne` | 8571927858099841155 | 17153355279331230467 |
| `bootstrap.wp_proofRestart` | 13548198366494139763 | 12816237642128330471 |
| `bootstrap.wp_proofUnserved` | 1898976193226862122 | 13312721747134309838 |
| `bootstrap.wp_proof_dist` | 17349192555709196287 | 15634467945700701235 |
| `rafthttp.addPeerToProber.implOk` | 1314482484133103307 | 14370164837020927767 |
| `storage.NewBackendQuota.wp_proof` | 2021075515305844087 | 15416271486915148735 |
| `transport.NewTimeoutTransport.implOk` | 3274184787638681809 | 12163972346443747629 |
| `v3rpc.logUnaryRequestStats.implOk` | 12271875183298300894 | 2053625506562042934 |
