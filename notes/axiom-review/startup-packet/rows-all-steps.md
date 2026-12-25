# The trust rows of each landing step

Measured on `lean` 1d76c19bb90, that is with the new Perennial pin 9d4e66fab. Branch `p2-su-landtrial3/2026-12-25`, never to land; no baseline was updated.
Pin: **new**, the step's tree and the one it is compared with were both built on it. **old**, built on `lean` 41231e0787b with the old pin only, where nothing moved. The pin move itself changes no row, value or opaque definition: compared on both pins at `lean` and at steps 2 to 7, 11 and 12.
A step's rows are its tree's fingerprints against the last step measured before it on the same pin, not against the recorded baseline. `lean` itself matches its baseline.

- **beyond**: names the step moves that its request does not list. **not moved**: names the request lists that do not move here. **other value**: listed, but with another value than shown.
- **text**: axioms whose own statement (the axiom and the spec definitions it names, comments left out) reads differently here than on the branch.
- A dash under "approves" means that the step changes nothing trusted. The state of the approvals is in `APPROVALS.md`.

| # | Branch | sha | Approves | Pin | Changed | New | Gone | Collections | Beyond | Not moved | Other value | Text |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | notes | `e81b185bca5` | nobody | - | 0 | 0 | 0 | 0 | none | none | 0 | no Lean file changes: not built |
| 2 | logger | `aa3be268c72` | Frans | new | 26 | 0 | 0 | 12 | none | none | 9 | none |
| 3 | listenconfig | `d9572caf7d9` | Frans | new | 71 | 0 | 0 | 29 | none | none | 24 | none |
| 4 | serve-fix | `c2e9bf156c6` | Frans, Upamanyu | new | 74 | 1 | 1 | 38 | none | none | 70 | none |
| 5 | errlog | `c684ef8aaf3` | E | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 5b | timeoutconn | `cd9c332f86a` | E | new | 12 | 0 | 0 | 18 | none | none | 12 | none |
| 6 | cfg | `efa57589314` | Frans | new | 81 | 0 | 0 | 36 | none | none | 70 | none |
| 7 | parseip | `e885e0340b4` | see request | new | 79 | 0 | 0 | 56 | none | none | 76 | none |
| 8 | mlaw | `516c6890b48` | - | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 9 | rest | `456f7c8ba3a` | - | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 10 | start | `bddbf7c9349` | - | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 11 | batch | `8906fdaa4c0` | Upamanyu, Frans | new | 28 | 0 | 0 | 27 | none | none | 27 | none |
| 12 | close | `0c441a18d8e` | - | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 13 | v3c | `db235f8a821` | - | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 14 | lisnone | `4fe3bbf0671` | E | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 15 | http1 | `02c88e8b62e` | E, Frans | new | 52 | 0 | 0 | 21 | none | none | 51 | none |
| 16 | maininit | `5784bfa0eb5` | E, Frans | new | 13 | 0 | 0 | 19 | none | none | 13 | none |
| 17 | omit | `99139f05600` | - | - | 0 | 0 | 0 | 0 | none | none | 0 | no Lean file changes: not built |
| 18 | omit2 | `51db411bbcd` | see request | new | 64 | 0 | 0 | 28 | none | 1 | 63 | none |
| 19 | etaxioms | `132b2b5d950` | - | new | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 20 | httpproxy | `b50404c8a7f` | E | new | 1 | 0 | 0 | 11 | none | none | 1 | none |
| 21 | preface | `25064e273aa` | E, Frans | new | 4 | 0 | 0 | 21 | none | 1 | 4 | none |

No step moves a row beyond its request. Steps 18 and 21 each list one row that an earlier step moved already; no other row of a request is missing. Every axiom whose row moves, and every spec definition it names, reads byte for byte as on the branch.
`http.ServerServe_implOk` counts as `http.Serve_implOk`: step 4 renames it, so later requests still list the old name.

Every value that differs from the one in a request has a cause: an earlier step (or p2-su-envis, landed) that the branch does not contain moves the same row, or, at step 16,
changes a constant that the row newly reaches.


## Step 2: p2-su-logger (`aa3be268c72`, tree `efe0643cd59`)

Against step 0 (lean). Request: `p2-su-logger/rows.after`.
- Collections that differ (12): etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, k8s-all-single-process, k8s-dist, k8s-robust, lease-timing, putget-dist, robust-scaffold, server, v3rpc
- Values that differ from the request, by what moved the row before: 9 by envis (landed). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (26 rows): changed `go_uber_org.zap.Config.TypeAssumptions`; new `go_uber_org.zap.Config.Build.impl`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 17011659736889519641 | 6021182616767326858 | 16342523530487284805 | envis | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 3925851892992362313 | 7264202509968987770 | 5451367005730344905 | envis | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 15805678621980281617 | 12121072611116588298 | 8279597899241410351 | envis | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 8195050813593611803 | 6604853741287703888 | 6543508071895408211 | envis | G1 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 15075413939308232766 | 8360708611379596077 | same value |  | G1 |
| `auth.newTokenProviderJWT.implOk` | 6500512556382501624 | 4649747961339330411 | same value |  | G1 |
| `auth.redactToken.implOk` | 9062254670330076454 | 4616543148524125869 | same value |  | G1 |
| `bootstrap.wp_proofOne` | 522395616107279213 | 10064829102335305750 | 4175988071107234017 | envis | G1 |
| `bootstrap.wp_proofRestart` | 948448400394284417 | 1626276977427938918 | 12469327374031145293 | envis | G1 |
| `bootstrap.wp_proofUnserved` | 4153841365385052456 | 12559882826731980831 | 17016896005181276616 | envis | G1 |
| `bootstrap.wp_proof_dist` | 997187067127820645 | 14262204535122717958 | 18298984303606464557 | envis | G1 |
| `membership.RaftCluster.String.implOk` | 16626511724129195254 | 10581507518386852489 | same value |  | G1 |
| `netutil.normalizeHost.implOk` | 10665481125517251591 | 8693670049024468548 | same value |  | G1 |
| `pbTxnRequestT_reg` | 13840729192601575774 | 6784036559674392681 | same value |  | G1 |
| `rafthttp.addPeerToProber.implOk` | 7752045336628765954 | 12927598240317337789 | same value |  | G1 |
| `snap.NewMessage.implOk` | 4124667897807829865 | 12492996355867527622 | same value |  | G1 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 10983135503051515531 | 6257984541438088556 | same value |  | G1 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 1849912207444266159 | 12611580558993408424 | same value |  | G1 |
| `storage.NewBackendQuota.wp_proof` | 11561677301911437554 | 13416038167667727305 | same value |  | G1 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 17001767069825181003 | 6702387892097129248 | same value |  | G1 |
| `streamKeyFromCtx.implOk` | 1132776832556162526 | 4484508775383599657 | same value |  | G1 |
| `transport.NewTimeoutTransport.implOk` | 16897210441625916923 | 7888769915340452688 | 14837089505280429357 | envis | G1 |
| `txn.WarnOfExpensiveRequest.implOk` | 8761204170492549589 | 16080459701847208694 | same value |  | G1 |
| `txn.WarnOfFailedRequest.implOk` | 15490797020344157899 | 14615864847832345760 | same value |  | G1 |
| `v3rpc.logUnaryRequestStats.implOk` | 17864356087311125203 | 17746291942979097204 | same value |  | G1 |
| `zap.Stack.implOk` | 1394164763762837310 | 2406831462474683193 | same value |  | G1 |

## Step 3: p2-su-listenconfig (`d9572caf7d9`, tree `fdb33132e20`)

Against step 2. Request: `notes/axiom-review/listenconfig-request/request.md`.
- Collections that differ (29): apply, cache-client, client, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, httpdriver, k8s, k8s-all-single-process, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, putget-dist, quepaxa, recipes, robust-scaffold, server, slice, snapshot, txn, v3rpc, watch
- Values that differ from the request, by what moved the row before: 9 by envis (landed), step 2 (logger); 13 by step 2 (logger); 2 by envis (landed). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (71 rows): changed `net.ListenConfig.TypeAssumptions`, `net.sysListener.TypeAssumptions`; new `net.ListenConfig.Listen.impl`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `AlarmMember.String.implOk` | 15783529964891505652 | 4153566087764487178 | same value |  | G1 |
| `EtcdServer.leaseTimeToLive.implOk` | 6021182616767326858 | 9254656830444699564 | 562799841390853512 | envis, step 2 | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 7264202509968987770 | 17330631971202415528 | 6070453211658466008 | envis, step 2 | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 12121072611116588298 | 2920511303490572684 | 11058153300220104826 | envis, step 2 | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 6604853741287703888 | 1174788114301110818 | 13087622604635502738 | envis, step 2 | G1 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 1745771760898444178 | 1677097414588235752 | same value |  | G1 |
| `Perennial.net.http.Serve.wp_proof` | 15945586030356890147 | 12843049857020173301 | same value |  | G1 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 413614338830422995 | 14503581444787496453 | same value |  | G1 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 8581558407322868207 | 3452945385136756941 | same value |  | G1 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 273211727280347317 | 3263506853543830847 | same value |  | G1 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 8287145538462714934 | 18323835966297996940 | same value |  | G1 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 13579597550538414580 | 16198296099455636570 | same value |  | G1 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 19186446322707045 | 7175381933004338731 | same value |  | G1 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 15859401411486753477 | 15366466054963099059 | same value |  | G1 |
| `RangeRequest.String.implOk` | 5980989481163292013 | 8613621616920804111 | same value |  | G1 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 8360708611379596077 | 11995038262535002519 | 5345834960214208624 | step 2 | G1 |
| `auth.newTokenProviderJWT.implOk` | 4649747961339330411 | 12209045862903098897 | 17559607814752875582 | step 2 | G1 |
| `auth.redactToken.implOk` | 4616543148524125869 | 1725047486026336219 | 1111438808053208380 | step 2 | G1 |
| `bootstrap.wp_proofOne` | 10064829102335305750 | 14917689211186256772 | 7049353838765356192 | envis, step 2 | G1 |
| `bootstrap.wp_proofRestart` | 1626276977427938918 | 12629187986217054212 | 7956778812247185192 | envis, step 2 | G1 |
| `bootstrap.wp_proofUnserved` | 12559882826731980831 | 7933981239966587993 | 11722899802381366169 | envis, step 2 | G1 |
| `bootstrap.wp_proof_dist` | 14262204535122717958 | 5337207445545259700 | 2354873459374503380 | envis, step 2 | G1 |
| `bridge.New.wp_proof` | 6414443737178495962 | 1863196783440340688 | same value |  | G1 |
| `bridge.bridge.Blackhole.wp_proof` | 6369047951511818993 | 770540434260641535 | same value |  | G1 |
| `bridge.bridge.DropConnections.wp_proof` | 10451674513830827831 | 9600228635231211649 | same value |  | G1 |
| `bridge.bridge.Unblackhole.wp_proof` | 1835071583338544369 | 12072294948093506563 | same value |  | G1 |
| `grpc.ClientConn.Invoke.wp_proof` | 17541209895740511848 | 2613544441905344730 | same value |  | G1 |
| `grpc.ClientConn.NewStream.wp_proof` | 6539289316462539267 | 1197146708244412117 | same value |  | G1 |
| `grpc.Server.Serve.wp_proof` | 6778123118267202949 | 17989039479268252451 | same value |  | G1 |
| `grpc.WithKeepaliveParams.wp_proof` | 1286529530176857351 | 10263676317776757481 | same value |  | G1 |
| `grpc_prometheus.NewServerMetrics.implOk` | 3888119514242489233 | 7314644580241853003 | same value |  | G1 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 7777361375706003256 | 3287134036245421722 | same value |  | G1 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 3997625729784311470 | 11130426149662929912 | same value |  | G1 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 7063795926596824752 | 9046344212650705058 | same value |  | G1 |
| `http.ClientGet_implOk` | 5058295824391224745 | 7835233611921703367 | 5628895879501706006 | envis | G1 |
| `http.CloseIdleConnections_implOk` | 16665761717057829270 | 7120860039180839044 | same value |  | G1 |
| `http.Error_implOk` | 6538480867197856083 | 403591229670856365 | same value |  | G1 |
| `http.Flush_implOk` | 2652189255432775493 | 13398425190700187147 | same value |  | G1 |
| `http.HandleFunc_implOk` | 8747592970925101503 | 14291440991422679145 | same value |  | G1 |
| `http.Handle_implOk` | 11107775038705978089 | 10236237202036630231 | same value |  | G1 |
| `http.NewRequest_implOk` | 6007277827789028351 | 16986684241115993425 | same value |  | G1 |
| `http.NewServeMux_implOk` | 8545020425269532568 | 2071974602501562822 | same value |  | G1 |
| `http.ReqBodyClose_implOk` | 1319272778470756329 | 13258315521476127491 | same value |  | G1 |
| `http.ReqContext_implOk` | 14380580897089304657 | 9046555226909406111 | same value |  | G1 |
| `http.RespCloseAny_implOk` | 8380185000277107222 | 5848732112456619352 | same value |  | G1 |
| `http.RespClose_implOk` | 11140614294490959366 | 2044752997387069568 | same value |  | G1 |
| `http.RespHeader_implOk` | 9510834049192111688 | 15989795122655364854 | same value |  | G1 |
| `http.Serve_implOk` | 522160947059517403 | 15945776454333528693 | same value |  | G1 |
| `http.WithContext_implOk` | 16070133181882472722 | 10522055627313844480 | same value |  | G1 |
| `http.bodyRead_implOk` | 1667472536216908274 | 3481842647226686184 | same value |  | G1 |
| `http.bodyStreamRead_implOk` | 7958119029836722060 | 11829780451566150758 | same value |  | G1 |
| `http.mux_handlerOk_okP` | 367418803936108946 | 7585773588232896080 | same value |  | G1 |
| `http.requestTooLarge_implOk` | 1555857578431230772 | 8116286070759679842 | same value |  | G1 |
| `http.respRead_implOk` | 13117594921806382141 | 7844763673896109731 | same value |  | G1 |
| `http.respWriteHeader_implOk` | 10693027761194224699 | 12579678681462232713 | same value |  | G1 |
| `http.respWrite_implOk` | 1928188100908996117 | 128664009520465231 | same value |  | G1 |
| `leasehttp.ClientDo.implOk` | 3758860569519853670 | 16012686257550668560 | 9181599546690636761 | envis | G1 |
| `membership.RaftCluster.String.implOk` | 10581507518386852489 | 1654514047962797011 | 11999329785342628608 | step 2 | G1 |
| `netutil.normalizeHost.implOk` | 8693670049024468548 | 13097948266379093814 | 14153191260175186377 | step 2 | G1 |
| `otelgrpc.NewServerHandler.implOk` | 2851230818501681631 | 16076710085786336017 | same value |  | G1 |
| `pbTxnRequestT_reg` | 6784036559674392681 | 12197960617563702931 | 17459236498281374192 | step 2 | G1 |
| `probing.NewHandler.implOk` | 18347810541444183883 | 5587836977584508985 | same value |  | G1 |
| `rafthttp.addPeerToProber.implOk` | 12927598240317337789 | 3196808933071642123 | 6891682776580974296 | step 2 | G1 |
| `storage.NewBackendQuota.wp_proof` | 13416038167667727305 | 1782206882105951543 | 4563378051661635016 | step 2 | G1 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 6702387892097129248 | 15716725156753349810 | 12712999298254587765 | step 2 | G1 |
| `streamKeyFromCtx.implOk` | 4484508775383599657 | 4511641095547963615 | 11919462996692627956 | step 2 | G1 |
| `transport.NewTimeoutTransport.implOk` | 7888769915340452688 | 7933597675021524634 | 2835604643446608708 | envis, step 2 | G1 |
| `txn.WarnOfExpensiveRequest.implOk` | 16080459701847208694 | 9543303320511269172 | 6896186580203070419 | step 2 | G1 |
| `txn.WarnOfFailedRequest.implOk` | 14615864847832345760 | 10489638027289610590 | 168075709228265057 | step 2 | G1 |
| `txnRequestStringer.String.implOk` | 9699837675424183392 | 15249273666133943786 | same value |  | G1 |
| `v3rpc.logUnaryRequestStats.implOk` | 17746291942979097204 | 15213966485495524654 | 12634106637551569077 | step 2 | G1 |

## Step 4: p2-su-serve-fix (`c2e9bf156c6`, tree `fa98523831a`)

Against step 3. Request: `notes/axiom-review/serve-repair/request.md`.
- New axioms: `http.ServerServe_implOk` 15395403729849086158
- Gone axioms: `http.Serve_implOk` 15945776454333528693
- Opaque definitions: new `Perennial.net.http.Server.Serve.impl`; gone `Perennial.net.http.Serve.impl`
- Collections that differ (38): apply, cache-client, cacher, client, clientgo-cache, clientgo-informers, compactor-pilot, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, httpdriver, k8s, k8s-all-single-process, k8s-apimodel, k8s-authz, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, mvccfull, putget-dist, quepaxa, recipes, robust-scaffold, server, server-raft, slice, snapshot, swiftpaxos, txn, v3rpc, watch
- Values that differ from the request, by what moved the row before: 46 by step 3 (listenconfig); 9 by envis (landed), step 2 (logger), step 3 (listenconfig); 13 by step 2 (logger), step 3 (listenconfig); 2 by envis (landed), step 3 (listenconfig). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (26 rows): changed `Net.NetConn`, `Net.NetEnd`
- **G2** (23 rows): changed `Net.NetConn`, `Net.NetEnd`, `net.http.Assumptions`, `net.http.Serve.impl`, `net.http.Server`, `net.http.Server.Serve.impl`, `net.http.Server.TypeAssumptions`, `net.http.Server.underlying`, `net.http.Server.zero_val`, `net.http.http2ServerConfig.TypeAssumptions`; gone `net.http.Server.nonempty_type`
- **G3** (11 rows): changed `Net.AcceptStep`, `Net.CloseOutcome`, `Net.ConnNames`, `Net.ConnNames.countable`, `Net.ConnNames.countable._proof_2`, `Net.ConnNames.enc`, `Net.DeadlineOutcome`, `Net.NetConn`, `Net.NetConn.abandoned`, `Net.NetConn.fresh`, `Net.NetConn.mk`, `Net.NetConn.setEnd`, `Net.NetConn.setLock`, `Net.NetConn.setOut` and 19 more; new `Net.ConnNames.e`, `Net.ConnNames.e0`, `Net.ConnNames.e1`, `Net.ExpiredOk`, `Net.NetConn.aExp`, `Net.NetConn.dExp`, `Net.NetConn.exp`, `Net.NetConn.setExp`, `Net.NetEnd.rdlSt`, `Net.NetEnd.rseq`, `Net.NetErr.ctorIdx`, `Net.expCtx`, `Net.expVal`, `Net.instDecidableEqNetErr` and 15 more; gone `net.http.Server.nonempty_type`
- **G4** (5 rows): changed `Net.NetConn`, `Net.NetEnd`, `net.http.Assumptions`, `net.http.Serve.impl`, `net.http.Server`, `net.http.Server.Serve.impl`, `net.http.Server.TypeAssumptions`, `net.http.Server.underlying`, `net.http.Server.zero_val`, `net.http.http2ServerConfig.TypeAssumptions`, `net.http.isPkgInit_inst`; gone `net.http.Server.nonempty_type`
- **G5** (4 rows): changed `Net.AcceptStep`, `Net.CloseOutcome`, `Net.ConnNames`, `Net.ConnNames.countable`, `Net.ConnNames.countable._proof_2`, `Net.ConnNames.enc`, `Net.DeadlineOutcome`, `Net.NetConn`, `Net.NetConn.abandoned`, `Net.NetConn.fresh`, `Net.NetConn.mk`, `Net.NetConn.setEnd`, `Net.NetConn.setLock`, `Net.NetConn.setOut` and 8 more; new `Net.ConnNames.e`, `Net.ConnNames.e0`, `Net.ConnNames.e1`, `Net.ExpiredOk`, `Net.NetConn.aExp`, `Net.NetConn.dExp`, `Net.NetConn.exp`, `Net.NetConn.setExp`, `Net.NetEnd.rseq`, `Net.NetErr.ctorIdx`, `Net.expCtx`, `Net.expVal`, `Net.instDecidableEqNetErr`, `Net.instDecidableEqNetErr._proof_1` and 14 more
- **G6** (3 rows): changed `Net.AcceptStep`, `Net.CloseOutcome`, `Net.ConnNames`, `Net.ConnNames.countable`, `Net.ConnNames.countable._proof_2`, `Net.ConnNames.enc`, `Net.DeadlineOutcome`, `Net.NetConn`, `Net.NetConn.abandoned`, `Net.NetConn.fresh`, `Net.NetConn.mk`, `Net.NetConn.setEnd`, `Net.NetConn.setLock`, `Net.NetConn.setOut` and 10 more; new `Net.ConnNames.e`, `Net.ConnNames.e0`, `Net.ConnNames.e1`, `Net.ExpiredOk`, `Net.NetConn.aExp`, `Net.NetConn.dExp`, `Net.NetConn.exp`, `Net.NetConn.setExp`, `Net.NetEnd.rdlSt`, `Net.NetEnd.rseq`, `Net.NetErr.ctorIdx`, `Net.expCtx`, `Net.expVal`, `Net.instDecidableEqNetErr` and 15 more
- **G7** (1 rows): changed `EtcdGrove.grpcServeTok`, `Net.AcceptStep`, `Net.CloseOutcome`, `Net.ConnNames`, `Net.ConnNames.countable`, `Net.ConnNames.countable._proof_2`, `Net.ConnNames.enc`, `Net.DeadlineOutcome`, `Net.NetConn`, `Net.NetConn.abandoned`, `Net.NetConn.fresh`, `Net.NetConn.mk`, `Net.NetConn.setEnd`, `Net.NetConn.setLock` and 11 more; new `EtcdGrove.RdSt`, `EtcdGrove.RdSt.ended`, `EtcdGrove.RdSt.failed`, `EtcdGrove.RdSt.live`, `EtcdGrove.addrMethodOk`, `EtcdGrove.boolMethodOk`, `EtcdGrove.connAddrsOk`, `EtcdGrove.connEOF`, `EtcdGrove.connEOF._proof_1`, `EtcdGrove.connErrOk`, `EtcdGrove.connErrOrNil`, `EtcdGrove.connMethodsOk`, `EtcdGrove.connOptOk`, `EtcdGrove.connPromoted` and 77 more
- **G8** (1 rows): changed `Net.AcceptStep`, `Net.CloseOutcome`, `Net.ConnNames`, `Net.ConnNames.countable`, `Net.ConnNames.countable._proof_2`, `Net.ConnNames.enc`, `Net.DeadlineOutcome`, `Net.NetConn`, `Net.NetConn.abandoned`, `Net.NetConn.fresh`, `Net.NetConn.mk`, `Net.NetConn.setEnd`, `Net.NetConn.setLock`, `Net.NetConn.setOut` and 18 more; new `Net.ConnNames.e`, `Net.ConnNames.e0`, `Net.ConnNames.e1`, `Net.ExpiredOk`, `Net.NetConn.aExp`, `Net.NetConn.dExp`, `Net.NetConn.exp`, `Net.NetConn.setExp`, `Net.NetEnd.rdlSt`, `Net.NetEnd.rseq`, `Net.NetErr.ctorIdx`, `Net.expCtx`, `Net.expVal`, `Net.instDecidableEqNetErr` and 15 more; gone `net.http.Server.nonempty_type`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `AlarmMember.String.implOk` | 4153566087764487178 | 6863515203097124703 | 2626714724773220693 | step 3 | G1 |
| `EtcdServer.leaseTimeToLive.implOk` | 9254656830444699564 | 12202331851135840131 | 4262022435015732805 | envis, step 2, step 3 | G3 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 17330631971202415528 | 477827258070218671 | 16714889001306404017 | envis, step 2, step 3 | G3 |
| `EtcdServer.monitorClusterVersions.implOk` | 2920511303490572684 | 6869812428266950487 | 13749473765267396275 | envis, step 2, step 3 | G3 |
| `EtcdServer.monitorStorageVersion.implOk` | 1174788114301110818 | 9940720219275311201 | 17347156434567291127 | envis, step 2, step 3 | G3 |
| `Perennial.encoding.gob.Decoder.Decode.implOk` | 3711808155742290124 | 12374564063270203062 | same value |  | G5 |
| `Perennial.encoding.gob.Encoder.EncodeW.implOk` | 4686629985992730027 | 4987504803434092525 | same value |  | G5 |
| `Perennial.encoding.gob.NewDecoder.implOk` | 8880311021165707057 | 14692439066240704339 | same value |  | G5 |
| `Perennial.encoding.gob.NewEncoder.implOk` | 15045627609289315735 | 4394536726598896789 | same value |  | G5 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 1677097414588235752 | 6411285480406339685 | 7765073655993183827 | step 3 | G2 |
| `Perennial.net.http.Serve.wp_proof` | 12843049857020173301 | 16740998917989133252 | 9305869888729412798 | step 3 | G3 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 14503581444787496453 | 32832179704956344 | 2075879725779048490 | step 3 | G4 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 3452945385136756941 | 16151526149173125296 | 14448548778545743342 | step 3 | G1 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 3263506853543830847 | 17100915860595440834 | 11829547749890921660 | step 3 | G1 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 18323835966297996940 | 12966258229151386429 | 17198538883238042771 | step 3 | G1 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 16198296099455636570 | 17294622346994515343 | 14425771422364149117 | step 3 | G1 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 7175381933004338731 | 14297667571840917330 | 12892169679775631936 | step 3 | G1 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 15366466054963099059 | 16343356553293816022 | 9893201328595337780 | step 3 | G1 |
| `RangeRequest.String.implOk` | 8613621616920804111 | 9542449927075534502 | 15851233908379103824 | step 3 | G1 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 11995038262535002519 | 8923754103812501666 | 16044042091065209299 | step 2, step 3 | G1 |
| `auth.newTokenProviderJWT.implOk` | 12209045862903098897 | 1524575426342238624 | 9757117865524670153 | step 2, step 3 | G1 |
| `auth.redactToken.implOk` | 1725047486026336219 | 9523914558531297238 | 3244262790801269819 | step 2, step 3 | G1 |
| `bootstrap.wp_proofOne` | 14917689211186256772 | 16742783068537461443 | 17134858073571366177 | envis, step 2, step 3 | G3 |
| `bootstrap.wp_proofRestart` | 12629187986217054212 | 17087711615157353323 | 5259617946159466993 | envis, step 2, step 3 | G3 |
| `bootstrap.wp_proofUnserved` | 7933981239966587993 | 2349094412681109534 | 1853505080449573156 | envis, step 2, step 3 | G3 |
| `bootstrap.wp_proof_dist` | 5337207445545259700 | 8822496505875798843 | 15497973840294388829 | envis, step 2, step 3 | G3 |
| `bridge.New.wp_proof` | 1863196783440340688 | 6948481510030560353 | 9179221576152583703 | step 3 | G6 |
| `bridge.bridge.Blackhole.wp_proof` | 770540434260641535 | 10023543461006345946 | 6698310197501567384 | step 3 | G1 |
| `bridge.bridge.DropConnections.wp_proof` | 9600228635231211649 | 9893447425195920916 | 507366509571397894 | step 3 | G1 |
| `bridge.bridge.Unblackhole.wp_proof` | 12072294948093506563 | 10510215038951580418 | 4159853068813782196 | step 3 | G1 |
| `grpc.ClientConn.Invoke.wp_proof` | 2613544441905344730 | 8391454639679421391 | 2186926864791407425 | step 3 | G6 |
| `grpc.ClientConn.NewStream.wp_proof` | 1197146708244412117 | 2575564123407795720 | 10082655733120938858 | step 3 | G6 |
| `grpc.Server.Serve.wp_proof` | 17989039479268252451 | 10036637869569002248 | 175432495061961514 | step 3 | G7 |
| `grpc.WithKeepaliveParams.wp_proof` | 10263676317776757481 | 4385824939911221492 | 15986431012191971910 | step 3 | G1 |
| `grpc_prometheus.NewServerMetrics.implOk` | 7314644580241853003 | 18197557526791048678 | 12001636483339834480 | step 3 | G1 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 3287134036245421722 | 12116179420079543555 | 5886879728005307557 | step 3 | G1 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 11130426149662929912 | 12068196186994928417 | 5643901338254787699 | step 3 | G1 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 9046344212650705058 | 4267780334667492083 | 6939959275135712005 | step 3 | G1 |
| `http.ClientGet_implOk` | 7835233611921703367 | 3918809091074103444 | 4360998116850518319 | envis, step 3 | G3 |
| `http.CloseIdleConnections_implOk` | 7120860039180839044 | 11753349431563001761 | 5796567688033034079 | step 3 | G2 |
| `http.Error_implOk` | 403591229670856365 | 17442800085297722868 | 9510131459320220846 | step 3 | G2 |
| `http.Flush_implOk` | 13398425190700187147 | 13595428167398884882 | 15689896427828628016 | step 3 | G2 |
| `http.HandleFunc_implOk` | 14291440991422679145 | 17828685663890139616 | 15308040491966920066 | step 3 | G2 |
| `http.Handle_implOk` | 10236237202036630231 | 1632510074150462606 | 2801261431588413284 | step 3 | G2 |
| `http.NewRequest_implOk` | 16986684241115993425 | 11634594176562854248 | 12790544300792159778 | step 3 | G2 |
| `http.NewServeMux_implOk` | 2071974602501562822 | 10207356356685968635 | 9881699733471850521 | step 3 | G2 |
| `http.ReqBodyClose_implOk` | 13258315521476127491 | 17022366441880758142 | 10436050357426531272 | step 3 | G2 |
| `http.ReqContext_implOk` | 9046555226909406111 | 3481103056786088094 | 11315952730416005108 | step 3 | G2 |
| `http.RespCloseAny_implOk` | 5848732112456619352 | 13247648623303153053 | 12316951681246459455 | step 3 | G2 |
| `http.RespClose_implOk` | 2044752997387069568 | 1873291220901848569 | 8468329834813410787 | step 3 | G2 |
| `http.RespHeader_implOk` | 15989795122655364854 | 17061343120532424775 | 12719633493760184981 | step 3 | G2 |
| `http.WithContext_implOk` | 10522055627313844480 | 9564713522354195813 | 15361720209297922195 | step 3 | G2 |
| `http.bodyRead_implOk` | 3481842647226686184 | 11862693661986741137 | 4457632336495448047 | step 3 | G2 |
| `http.bodyStreamRead_implOk` | 11829780451566150758 | 11269222543802393819 | 11104706173254223285 | step 3 | G2 |
| `http.mux_handlerOk_okP` | 7585773588232896080 | 398748143184085777 | 8264292722571988759 | step 3 | G2 |
| `http.requestTooLarge_implOk` | 8116286070759679842 | 7357885627785884415 | 17080348438421117861 | step 3 | G2 |
| `http.respRead_implOk` | 7844763673896109731 | 14701684396608772878 | 18071304320050691580 | step 3 | G2 |
| `http.respWriteHeader_implOk` | 12579678681462232713 | 17481823513770392600 | 4695348344199826606 | step 3 | G2 |
| `http.respWrite_implOk` | 128664009520465231 | 17104569706293699402 | 17373763426912546644 | step 3 | G2 |
| `leasehttp.ClientDo.implOk` | 16012686257550668560 | 1380439727921823447 | 12127931369540759692 | envis, step 3 | G3 |
| `membership.RaftCluster.String.implOk` | 1654514047962797011 | 9504519586118801214 | 16095339700375857931 | step 2, step 3 | G1 |
| `netutil.normalizeHost.implOk` | 13097948266379093814 | 4843333439616940907 | 10941535379494429474 | step 2, step 3 | G1 |
| `otelgrpc.NewServerHandler.implOk` | 16076710085786336017 | 3705374822697257980 | 16698529395678797462 | step 3 | G2 |
| `pbTxnRequestT_reg` | 12197960617563702931 | 12646096759319262974 | 9009458141272177827 | step 2, step 3 | G1 |
| `probing.NewHandler.implOk` | 5587836977584508985 | 15329435742113470642 | 18080739221942049716 | step 3 | G4 |
| `rafthttp.addPeerToProber.implOk` | 3196808933071642123 | 11177488092214165544 | 17258960719636524469 | step 2, step 3 | G4 |
| `storage.NewBackendQuota.wp_proof` | 1782206882105951543 | 302072528315895624 | 1582470010711331225 | step 2, step 3 | G4 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 15716725156753349810 | 5445818813558525159 | 9351398834262907490 | step 2, step 3 | G2 |
| `streamKeyFromCtx.implOk` | 4511641095547963615 | 8430284505471241290 | 7325325370745527859 | step 2, step 3 | G1 |
| `transport.NewTimeoutTransport.implOk` | 7933597675021524634 | 9239007163915877563 | 3028626707876975371 | envis, step 2, step 3 | G8 |
| `txn.WarnOfExpensiveRequest.implOk` | 9543303320511269172 | 14654132143789634329 | 941490984016656776 | step 2, step 3 | G1 |
| `txn.WarnOfFailedRequest.implOk` | 10489638027289610590 | 18061140367755099419 | 8339689896087765646 | step 2, step 3 | G1 |
| `txnRequestStringer.String.implOk` | 15249273666133943786 | 10230383268197696287 | 872913073016958401 | step 3 | G1 |
| `v3rpc.logUnaryRequestStats.implOk` | 15213966485495524654 | 12551564086107460805 | 3574101619837812252 | step 2, step 3 | G4 |

## Step 5: p2-su-errlog (`c684ef8aaf3`, tree `3d9f9ac31fb`)

Against step 4. Request: `p2-su-errlog/request.md` (no rows).
No row moves, no collection differs.


## Step 5b: p2-su-timeoutconn (`cd9c332f86a`, tree `01e8b2dbd32`)

Against step 5. Request: `landing/ROWS-timeoutconn.md`.
- Collections that differ (18): apply, cache-client, client, etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, k8s-all-single-process, k8s-dist, k8s-robust, lease-served, lease-timing, putget-dist, robust-scaffold, server, slice, snapshot, v3rpc
- Values that differ from the request, by what moved the row before: 9 by envis (landed), step 2 (logger); 3 by step 2 (logger). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (12 rows): changed `go_etcd_io.etcd.client.pkg.v3.transport.rwTimeoutListener.Accept.impl`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.Read.impl`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.TypeAssumptions`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.Write.impl`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.fieldsUnsealed`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.mk`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.zero_val`; new `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.SetDeadline.impl`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.SetReadDeadline.impl`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.mu'`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.readErr'`, `go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn.startRead.impl`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 12202331851135840131 | 9989868968195690651 | 6547286039901236603 | envis, step 2 | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 477827258070218671 | 2286075349656996147 | 11175783535873863311 | envis, step 2 | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 6869812428266950487 | 6024776288812078779 | 13069785334278132361 | envis, step 2 | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 9940720219275311201 | 8785293308364768553 | 10073004661538687749 | envis, step 2 | G1 |
| `bootstrap.wp_proofOne` | 16742783068537461443 | 13937956171840068843 | 17153355279331230467 | envis, step 2 | G1 |
| `bootstrap.wp_proofRestart` | 17087711615157353323 | 17654985032966783671 | 12816237642128330471 | envis, step 2 | G1 |
| `bootstrap.wp_proofUnserved` | 2349094412681109534 | 11593847334968896026 | 13312721747134309838 | envis, step 2 | G1 |
| `bootstrap.wp_proof_dist` | 8822496505875798843 | 5008595285213508903 | 15634467945700701235 | envis, step 2 | G1 |
| `rafthttp.addPeerToProber.implOk` | 11177488092214165544 | 11520317908169193960 | 14370164837020927767 | step 2 | G1 |
| `storage.NewBackendQuota.wp_proof` | 302072528315895624 | 15217444155778657636 | 15416271486915148735 | step 2 | G1 |
| `transport.NewTimeoutTransport.implOk` | 9239007163915877563 | 15425814296823152015 | 12163972346443747629 | envis, step 2 | G1 |
| `v3rpc.logUnaryRequestStats.implOk` | 12551564086107460805 | 7292830219204709897 | 2053625506562042934 | step 2 | G1 |

## Step 6: p2-su-cfg (`efa57589314`, tree `c9ef8a498f0`)

Against step 5b. Request: packet, parts 1 and 2.
- Collections that differ (36): apply, backend, bbolt-etcdapi, cache-client, client, compactor-pilot, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, httpdriver, k8s, k8s-all-single-process, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, mvccfull, putget-dist, quepaxa, rabia, raft-witness, recipes, robust-scaffold, server, slice, snapshot, swiftpaxos, txn, v3rpc, watch
- Not in the request because an earlier step introduces them: `http.ServerServe_implOk` (step 4)
- In the request, but an earlier step (or this one) removes them: `http.Serve_implOk` (step 4)
- The branch already contained the change of step(s) 2 (found by equal values).
- Values that differ from the request, by what moved the row before: 56 by step 3 (listenconfig), step 4 (serve-fix); 9 by envis (landed), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn); 2 by envis (landed), step 3 (listenconfig), step 4 (serve-fix); 3 by step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (22 rows): changed `os.Assumptions`; new `os.ErrNotExist`, `os.IsNotExist`, `os.IsNotExist.impl`
- **G2** (13 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `google_golang_org.grpc.grpclog.NewLoggerV2`, `google_golang_org.grpc.grpclog.NewLoggerV2.impl`, `google_golang_org.grpc.grpclog.internal.NewLoggerV2`, `google_golang_org.grpc.grpclog.internal.NewLoggerV2.impl`, `google_golang_org.grpc.grpclog.internal.combineLoggers`, `google_golang_org.grpc.grpclog.internal.combineLoggers.impl`, `google_golang_org.grpc.grpclog.internal.loggerT.fields`, `google_golang_org.grpc.grpclog.internal.loggerT.fieldsUnsealed`, `google_golang_org.grpc.grpclog.internal.loggerT.jsonFormat'`, `google_golang_org.grpc.grpclog.internal.loggerT.m'`, `google_golang_org.grpc.grpclog.internal.loggerT.mk`, `google_golang_org.grpc.grpclog.internal.loggerT.v'`, `os.IsNotExist`, `os.IsNotExist.impl`; gone `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G3** (13 rows): changed `os.Assumptions`; new `os.IsNotExist`, `os.IsNotExist.impl`
- **G4** (9 rows): changed `go_etcd_io.etcd.cache.v3.clientv3_is_pkg_init_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions`, `go_etcd_io.etcd.server.v3.etcdserver.isPkgInit_inst`, `go_uber_org.zap.Assumptions`, `go_uber_org.zap.isPkgInit_inst`, `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.sugarOk`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConsoleLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.JSONLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths`, `go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.isPkgInit_inst`, `go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit`, `go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit._proof_1` and 34 more; gone `go_etcd_io.etcd.cache.v3.logutil_is_pkg_init_inst`, `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G5** (5 rows): changed `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `google_golang_org.grpc.grpclog.NewLoggerV2`, `google_golang_org.grpc.grpclog.NewLoggerV2.impl`, `google_golang_org.grpc.grpclog.internal.NewLoggerV2`, `google_golang_org.grpc.grpclog.internal.NewLoggerV2.impl`, `google_golang_org.grpc.grpclog.internal.combineLoggers`, `google_golang_org.grpc.grpclog.internal.combineLoggers.impl`, `google_golang_org.grpc.grpclog.internal.loggerT.fields`, `google_golang_org.grpc.grpclog.internal.loggerT.fieldsUnsealed`, `google_golang_org.grpc.grpclog.internal.loggerT.jsonFormat'`, `google_golang_org.grpc.grpclog.internal.loggerT.m'`, `google_golang_org.grpc.grpclog.internal.loggerT.mk`, `google_golang_org.grpc.grpclog.internal.loggerT.v'`, `os.ErrNotExist`, `os.IsNotExist` and 1 more; gone `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G6** (4 rows): changed `go_uber_org.zap.Assumptions`, `go_uber_org.zap.isPkgInit_inst`, `os.Assumptions`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.nopLogger`, `EtcdGrove.zap.nopLoggerB`, `EtcdGrove.zap.sugarOk`, `EtcdGrove.zapLoggerOk`, `go_uber_org.zap.ReplaceGlobals`, `go_uber_org.zap.ReplaceGlobals.impl`, `go_uber_org.zap._globalL`, `go_uber_org.zap._globalMu`, `go_uber_org.zap._globalS`, `go_uber_org.zap.isInit`, `os.IsNotExist`, `os.IsNotExist.impl`
- **G7** (3 rows): changed `go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions`, `go_uber_org.zap.Assumptions`, `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `go_etcd_io.etcd.client.pkg.v3.logutil.ConsoleLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultZapLoggerConfig`, `go_etcd_io.etcd.client.pkg.v3.logutil.JSONLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths`, `go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.mergePaths`, `go_etcd_io.etcd.client.pkg.v3.logutil.mergePaths.impl`, `go_uber_org.zap.ReplaceGlobals`, `go_uber_org.zap.ReplaceGlobals.impl`, `go_uber_org.zap._globalL` and 17 more; gone `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G8** (3 rows): changed `go_etcd_io.etcd.cache.v3.clientv3_is_pkg_init_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions`, `go_uber_org.zap.Assumptions`, `go_uber_org.zap.isPkgInit_inst`, `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.sugarOk`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConsoleLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultZapLoggerConfig`, `go_etcd_io.etcd.client.pkg.v3.logutil.JSONLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths`, `go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths.impl`, `go_etcd_io.etcd.client.pkg.v3.logutil.isPkgInit_inst`, `go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit` and 35 more; gone `go_etcd_io.etcd.cache.v3.logutil_is_pkg_init_inst`, `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G9** (2 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `go_uber_org.zap.Assumptions`, `go_uber_org.zap.isPkgInit_inst`, `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.sugarOk`, `go_uber_org.zap.ReplaceGlobals`, `go_uber_org.zap.ReplaceGlobals.impl`, `go_uber_org.zap._globalL`, `go_uber_org.zap._globalMu`, `go_uber_org.zap._globalS`, `go_uber_org.zap.isInit`, `google_golang_org.grpc.grpclog.NewLoggerV2`, `google_golang_org.grpc.grpclog.NewLoggerV2.impl`, `google_golang_org.grpc.grpclog.internal.NewLoggerV2`, `google_golang_org.grpc.grpclog.internal.NewLoggerV2.impl`, `google_golang_org.grpc.grpclog.internal.combineLoggers` and 9 more; gone `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G10** (2 rows): changed `go_uber_org.zap.Assumptions`, `go_uber_org.zap.isPkgInit_inst`, `os.Assumptions`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.sugarOk`, `go_uber_org.zap.ReplaceGlobals`, `go_uber_org.zap.ReplaceGlobals.impl`, `go_uber_org.zap._globalL`, `go_uber_org.zap._globalMu`, `go_uber_org.zap._globalS`, `go_uber_org.zap.isInit`, `os.IsNotExist`, `os.IsNotExist.impl`
- **G11** (2 rows): changed `go_uber_org.zap.Assumptions`, `os.Assumptions`; new `go_uber_org.zap.ReplaceGlobals`, `go_uber_org.zap.ReplaceGlobals.impl`, `go_uber_org.zap._globalL`, `go_uber_org.zap._globalMu`, `go_uber_org.zap._globalS`, `os.ErrNotExist`, `os.IsNotExist`, `os.IsNotExist.impl`
- **G12** (1 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `go_uber_org.zap.Assumptions`, `go_uber_org.zap.isPkgInit_inst`, `google_golang_org.grpc.grpclog.Assumptions`, `google_golang_org.grpc.grpclog.internal.Assumptions`, `google_golang_org.grpc.grpclog.internal.loggerT`, `google_golang_org.grpc.grpclog.internal.loggerT.TypeAssumptions`, `google_golang_org.grpc.grpclog.internal.loggerT.underlying`, `google_golang_org.grpc.grpclog.internal.loggerT.zero_val`, `os.Assumptions`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.nopLogger`, `EtcdGrove.zap.nopLoggerB`, `EtcdGrove.zap.sugarOk`, `EtcdGrove.zapLoggerOk`, `go_uber_org.zap.ReplaceGlobals`, `go_uber_org.zap.ReplaceGlobals.impl`, `go_uber_org.zap._globalL`, `go_uber_org.zap._globalMu`, `go_uber_org.zap._globalS`, `go_uber_org.zap.isInit`, `google_golang_org.grpc.grpclog.NewLoggerV2`, `google_golang_org.grpc.grpclog.NewLoggerV2.impl` and 12 more; gone `google_golang_org.grpc.grpclog.internal.loggerT.nonempty_type`
- **G13** (1 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `go_uber_org.zap.isPkgInit_inst`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.nopLogger`, `EtcdGrove.zap.nopLoggerB`, `EtcdGrove.zap.sugarOk`, `EtcdGrove.zapLoggerOk`, `go_uber_org.zap.Logger`, `go_uber_org.zap.SugaredLogger`, `go_uber_org.zap._globalL`, `go_uber_org.zap._globalMu`, `go_uber_org.zap._globalS`, `go_uber_org.zap.isInit`, `go_uber_org.zap.zapcore.Clock`, `go_uber_org.zap.zapcore.Core` and 5 more
- **G14** (1 rows): changed `go_etcd_io.etcd.cache.v3.clientv3_is_pkg_init_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.google_golang_org_grpc_grpclog_internal_is_pkg_init_inst`, `go_uber_org.zap.isPkgInit_inst`; new `EtcdGrove.zap.globalLoggers`, `EtcdGrove.zap.globalsInv`, `EtcdGrove.zap.nopLogger`, `EtcdGrove.zap.nopLoggerB`, `EtcdGrove.zap.sugarOk`, `EtcdGrove.zapLoggerOk`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat`, `go_etcd_io.etcd.client.pkg.v3.logutil.DefaultZapLoggerConfig`, `go_etcd_io.etcd.client.pkg.v3.logutil.isPkgInit_inst`, `go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit`, `go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit._proof_1`, `go_uber_org.zap.AtomicLevel`, `go_uber_org.zap.AtomicLevel.AtomicLevel_typed_pointsto`, `go_uber_org.zap.AtomicLevel.AtomicLevel_typed_pointsto._proof_1` and 58 more; gone `go_etcd_io.etcd.cache.v3.logutil_is_pkg_init_inst`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `AlarmMember.String.implOk` | 6863515203097124703 | 13132131710591228659 | 2268510239267836360 | step 3, step 4 | G2 |
| `DescribeConfChange.wp_proof` | 6408005603014363478 | 17664480768752828996 | same value |  | G3 |
| `EtcdServer.leaseTimeToLive.implOk` | 9989868968195690651 | 18130449003860852791 | 9457353645139066209 | envis, step 3, step 4, step 5b | G4 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 2286075349656996147 | 17651162845914530015 | 7837461902029203333 | envis, step 3, step 4, step 5b | G4 |
| `EtcdServer.monitorClusterVersions.implOk` | 6024776288812078779 | 5332483913843688431 | 3826326041301102443 | envis, step 3, step 4, step 5b | G4 |
| `EtcdServer.monitorStorageVersion.implOk` | 8785293308364768553 | 9580968151088025921 | 15619919378228787467 | envis, step 3, step 4, step 5b | G4 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 6411285480406339685 | 16977592500022366921 | 6452696878733702886 | step 3, step 4 | G1 |
| `Perennial.net.http.Serve.wp_proof` | 16740998917989133252 | 5944495674604573310 | 17637787967747906985 | step 3, step 4 | G3 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 32832179704956344 | 16432786542499822518 | 15835383622861998721 | step 3, step 4 | G3 |
| `Perennial.os.signal.Notify.implOkQuietSigs` | 18298442903110237055 | 15031936761476073901 | same value |  | G3 |
| `Perennial.os.signal.Notify.implOkUsr1Sigs` | 18158829761680402696 | 3350816600206183594 | same value |  | G3 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 16151526149173125296 | 11921610110278465448 | 10272406275517749375 | step 3, step 4 | G2 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 17100915860595440834 | 10360708498597464994 | 16191044019513830749 | step 3, step 4 | G2 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 12966258229151386429 | 6381992131827779149 | 16217863924836826662 | step 3, step 4 | G2 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 17294622346994515343 | 11054810624879825651 | 9624006238537779432 | step 3, step 4 | G2 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 14297667571840917330 | 16174123613574068842 | 10218386139812656301 | step 3, step 4 | G2 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 16343356553293816022 | 3766421427475558710 | 1715705877760176917 | step 3, step 4 | G2 |
| `RangeRequest.String.implOk` | 9542449927075534502 | 14487534524726045282 | 7251105674729963281 | step 3, step 4 | G2 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 8923754103812501666 | 531516995147784486 | 16226002151305483729 | step 3, step 4 | G9 |
| `auth.newTokenProviderJWT.implOk` | 1524575426342238624 | 9546776871580429432 | 16624891955910264579 | step 3, step 4 | G9 |
| `auth.redactToken.implOk` | 9523914558531297238 | 4688156568222745644 | 5886119448852840411 | step 3, step 4 | G12 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 4855310427475553430 | 9618274921941190828 | same value |  | G13 |
| `bootstrap.wp_proofOne` | 13937956171840068843 | 18057228131532375171 | 5019114579710119073 | envis, step 3, step 4, step 5b | G4 |
| `bootstrap.wp_proofRestart` | 17654985032966783671 | 7117738041753327163 | 5331545370610687697 | envis, step 3, step 4, step 5b | G4 |
| `bootstrap.wp_proofUnserved` | 11593847334968896026 | 4792349865544777174 | 15254313394719289140 | envis, step 3, step 4, step 5b | G4 |
| `bootstrap.wp_proof_dist` | 5008595285213508903 | 15681230050967453483 | 15496612682612946481 | envis, step 3, step 4, step 5b | G4 |
| `bridge.New.wp_proof` | 6948481510030560353 | 2690803013896084283 | 16813550778153122496 | step 3, step 4 | G3 |
| `bridge.bridge.Blackhole.wp_proof` | 10023543461006345946 | 12061653664721529604 | 12689898414281406371 | step 3, step 4 | G3 |
| `bridge.bridge.DropConnections.wp_proof` | 9893447425195920916 | 5801526381083720210 | 7956354056628567453 | step 3, step 4 | G3 |
| `bridge.bridge.Unblackhole.wp_proof` | 10510215038951580418 | 1915334970092992472 | 12275466399624354855 | step 3, step 4 | G3 |
| `context.WithCancelValCtx.wp_core` | 9880620829548288589 | 9364277319306756017 | same value |  | G14 |
| `grpc.ClientConn.Invoke.wp_proof` | 8391454639679421391 | 13549161188402747451 | 6921763142797289248 | step 3, step 4 | G2 |
| `grpc.ClientConn.NewStream.wp_proof` | 2575564123407795720 | 17536239908864110540 | 10952325161961925707 | step 3, step 4 | G2 |
| `grpc.Server.Serve.wp_proof` | 10036637869569002248 | 16164459346093195984 | 12869259939303964741 | step 3, step 4 | G2 |
| `grpc.WithKeepaliveParams.wp_proof` | 4385824939911221492 | 13961976759691471160 | 13451310666793789507 | step 3, step 4 | G2 |
| `grpc_prometheus.NewServerMetrics.implOk` | 18197557526791048678 | 9461218027439926713 | 13350354659455092806 | step 3, step 4 | G5 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 12116179420079543555 | 12723883827279477488 | 9780522461150546451 | step 3, step 4 | G5 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 12068196186994928417 | 16062998384118242542 | 5419588366165546329 | step 3, step 4 | G5 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 4267780334667492083 | 3602417206271214652 | 8424991296690553559 | step 3, step 4 | G5 |
| `http.ClientGet_implOk` | 3918809091074103444 | 15597285840398964118 | 13527234324275683834 | envis, step 3, step 4 | G3 |
| `http.CloseIdleConnections_implOk` | 11753349431563001761 | 10389800801006847185 | 11747215395205878878 | step 3, step 4 | G1 |
| `http.Error_implOk` | 17442800085297722868 | 6812904375809850120 | 3127192851138129679 | step 3, step 4 | G1 |
| `http.Flush_implOk` | 13595428167398884882 | 15019792478285350014 | 7340846227017901633 | step 3, step 4 | G1 |
| `http.HandleFunc_implOk` | 17828685663890139616 | 5889962653617593640 | 5453213518506155303 | step 3, step 4 | G1 |
| `http.Handle_implOk` | 1632510074150462606 | 1352140468093220014 | 2431153393256280561 | step 3, step 4 | G1 |
| `http.NewRequest_implOk` | 11634594176562854248 | 13349670718405761632 | 12794845528467677967 | step 3, step 4 | G1 |
| `http.NewServeMux_implOk` | 10207356356685968635 | 3581027086455644903 | 12868590871866923428 | step 3, step 4 | G1 |
| `http.ReqBodyClose_implOk` | 17022366441880758142 | 8861965977696991346 | 15196476661694958005 | step 3, step 4 | G1 |
| `http.ReqContext_implOk` | 3481103056786088094 | 18247429132508121246 | 8638941155779694601 | step 3, step 4 | G1 |
| `http.RespCloseAny_implOk` | 13247648623303153053 | 5209466531449455537 | 11141595627452693426 | step 3, step 4 | G1 |
| `http.RespClose_implOk` | 1873291220901848569 | 8877135319667371101 | 14283122183281153778 | step 3, step 4 | G1 |
| `http.RespHeader_implOk` | 17061343120532424775 | 1315520897949982095 | 10799879542364433528 | step 3, step 4 | G1 |
| `http.ServerServe_implOk` | 15395403729849086158 | 13077850892749936700 | new in step 4 |  | G3 |
| `http.WithContext_implOk` | 9564713522354195813 | 7771568444479492801 | 1907425140953944198 | step 3, step 4 | G1 |
| `http.bodyRead_implOk` | 11862693661986741137 | 7213285241472658833 | 9761487656527203290 | step 3, step 4 | G1 |
| `http.bodyStreamRead_implOk` | 11269222543802393819 | 14924704963024486255 | 17648672430808616984 | step 3, step 4 | G1 |
| `http.mux_handlerOk_okP` | 398748143184085777 | 17241772341683622217 | 2727735684310811794 | step 3, step 4 | G1 |
| `http.requestTooLarge_implOk` | 7357885627785884415 | 6773379027781897923 | 16346666294705502120 | step 3, step 4 | G1 |
| `http.respRead_implOk` | 14701684396608772878 | 16061507441742278954 | 3296300815706316209 | step 3, step 4 | G1 |
| `http.respWriteHeader_implOk` | 17481823513770392600 | 4338812100041944932 | 1808840436190819591 | step 3, step 4 | G1 |
| `http.respWrite_implOk` | 17104569706293699402 | 12966193438716420526 | 5181799833528354081 | step 3, step 4 | G1 |
| `leasehttp.ClientDo.implOk` | 1380439727921823447 | 13047617558878468769 | 6579339373664365865 | envis, step 3, step 4 | G3 |
| `membership.RaftCluster.String.implOk` | 9504519586118801214 | 8275005331830406 | 7996355005756751401 | step 3, step 4 | G6 |
| `netutil.normalizeHost.implOk` | 4843333439616940907 | 6014640603078064939 | 3654436938739245468 | step 3, step 4 | G6 |
| `os.Getpagesize.implOk` | 5636875454447865757 | 5786832145342143509 | same value |  | G1 |
| `otelgrpc.NewServerHandler.implOk` | 3705374822697257980 | 3094601054629542803 | 453023485003971568 | step 3, step 4 | G5 |
| `pbTxnRequestT_reg` | 12646096759319262974 | 4057000623833838329 | 11010503562693460058 | step 3, step 4 | G7 |
| `probing.NewHandler.implOk` | 15329435742113470642 | 3212883428237051436 | 11641377199081618465 | step 3, step 4 | G3 |
| `rafthttp.addPeerToProber.implOk` | 11520317908169193960 | 11838521732957438290 | 16624236658503107315 | step 3, step 4, step 5b | G10 |
| `snap.NewMessage.implOk` | 12492996355867527622 | 6050669960707220166 | same value |  | G11 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 6257984541438088556 | 12593827822508480730 | same value |  | G10 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 12611580558993408424 | 13248615654261428020 | same value |  | G11 |
| `storage.NewBackendQuota.wp_proof` | 15217444155778657636 | 6586687207438028172 | 14863595656471871457 | step 3, step 4, step 5b | G8 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 5445818813558525159 | 10998173890728129512 | 4472669595413656371 | step 3, step 4 | G7 |
| `streamKeyFromCtx.implOk` | 8430284505471241290 | 12345792553543402757 | 6427732553724484922 | step 3, step 4 | G7 |
| `transport.NewTimeoutTransport.implOk` | 15425814296823152015 | 6771201061399369079 | 8988649470015607133 | envis, step 3, step 4, step 5b | G6 |
| `txn.WarnOfExpensiveRequest.implOk` | 14654132143789634329 | 12985894328147119109 | 9795086939087265666 | step 3, step 4 | G8 |
| `txn.WarnOfFailedRequest.implOk` | 18061140367755099419 | 5095760874827796419 | 6253867949997250408 | step 3, step 4 | G8 |
| `txnRequestStringer.String.implOk` | 10230383268197696287 | 1011768731864876123 | 17513331683379819028 | step 3, step 4 | G2 |
| `v3rpc.logUnaryRequestStats.implOk` | 7292830219204709897 | 14695112971039298813 | 10513631669591632800 | step 3, step 4, step 5b | G4 |
| `zap.Stack.implOk` | 2406831462474683193 | 2962310331837319401 | same value |  | G6 |

## Step 7: p2-su-parseip (`e885e0340b4`, tree `73dc3ca37cb`)

Against step 6. Request: packet, part 3.
- Opaque definitions: new none; gone `Perennial.net.netip.Addr.Is4.impl`, `Perennial.net.netip.ParseAddr.impl`
- Collections that differ (56): apply, backend, cache, cache-client, cacher, client, clientgo-cache, clientgo-informers, compactor-pilot, concurrency, craq, epaxos, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, gryff, hraft, hraft-antithesis, hraft-antithesis-nocrash, httpdriver, k8s, k8s-all-single-process, k8s-apimodel, k8s-authz, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, leasing, models-net, mvcc, mvcc-compaction, mvccfull, putget-dist, quepaxa, read, recipes, robust-scaffold, rpcdriver, server, server-raft, slice, snapshot, swiftpaxos, txn, v3rpc, wal-fsext, wal-safe, wal-tester, watch
- Not in the request because an earlier step introduces them: `http.ServerServe_implOk` (step 4)
- In the request, but an earlier step (or this one) removes them: `http.Serve_implOk` (step 4)
- Values that differ from the request, by what moved the row before: 46 by step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 9 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 6 (cfg); 10 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 2 by step 6 (cfg); 2 by envis (landed), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 3 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 6 (cfg); 4 by step 2 (logger), step 6 (cfg). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (37 rows): changed `net.Assumptions`, `net.Dialer.TypeAssumptions`, `net.Resolver.TypeAssumptions`, `net.TCPAddr.TypeAssumptions`, `net.UDPAddr.TypeAssumptions`, `net.UDPConn.TypeAssumptions`, `net.addrPortUDPAddr.TypeAssumptions`, `net.isPkgInit_inst`, `net.netip.Addr`, `net.netip.Addr.Is4.impl`, `net.netip.Addr.TypeAssumptions`, `net.netip.Addr.underlying`, `net.netip.Addr.zero_val`, `net.netip.Assumptions` and 17 more; new `net.ParseIP`, `net.ParseIP.impl`, `net.netip.Addr.As16.impl`, `net.netip.Addr.Is6.impl`, `net.netip.Addr.WithZone.impl`, `net.netip.Addr.Zone.impl`, `net.netip.Addr.addr'`, `net.netip.Addr.fields`, `net.netip.Addr.fieldsUnsealed`, `net.netip.Addr.mk`, `net.netip.Addr.z'`, `net.netip.AddrFrom16`, `net.netip.AddrFrom16.impl`, `net.netip.AddrFrom4` and 74 more; gone `net.netip.Addr.nonempty_type`, `net.netip.addrDetail.nonempty_type`, `net.netip.parseAddrError.nonempty_type`, `net.netip.uint128.nonempty_type`
- **G2** (29 rows): changed `net.Assumptions`, `net.Dialer.TypeAssumptions`, `net.Resolver.TypeAssumptions`, `net.TCPAddr.TypeAssumptions`, `net.UDPAddr.TypeAssumptions`, `net.UDPConn.TypeAssumptions`, `net.addrPortUDPAddr.TypeAssumptions`, `net.netip.Addr`, `net.netip.Addr.Is4.impl`, `net.netip.Addr.TypeAssumptions`, `net.netip.Addr.underlying`, `net.netip.Addr.zero_val`, `net.netip.Assumptions`, `net.netip.ParseAddr.impl` and 14 more; new `net.ParseIP`, `net.ParseIP.impl`, `net.netip.Addr.As16.impl`, `net.netip.Addr.Is6.impl`, `net.netip.Addr.WithZone.impl`, `net.netip.Addr.Zone.impl`, `net.netip.Addr.addr'`, `net.netip.Addr.fields`, `net.netip.Addr.fieldsUnsealed`, `net.netip.Addr.mk`, `net.netip.Addr.z'`, `net.netip.AddrFrom16`, `net.netip.AddrFrom16.impl`, `net.netip.AddrFrom4` and 55 more; gone `net.netip.Addr.nonempty_type`, `net.netip.addrDetail.nonempty_type`, `net.netip.parseAddrError.nonempty_type`, `net.netip.uint128.nonempty_type`
- **G3** (4 rows): changed `net.Assumptions`, `net.Dialer.TypeAssumptions`, `net.Resolver.TypeAssumptions`, `net.TCPAddr.TypeAssumptions`, `net.UDPAddr.TypeAssumptions`, `net.UDPConn.TypeAssumptions`, `net.addrPortUDPAddr.TypeAssumptions`, `net.isPkgInit_inst`, `net.policyTable.TypeAssumptions`, `net.sysDialer.TypeAssumptions`; new `net.ParseIP`, `net.ParseIP.impl`, `net.netip.Addr`, `net.netip.Addr.As16.impl`, `net.netip.Addr.Is4.impl`, `net.netip.Addr.Is6.impl`, `net.netip.Addr.TypeAssumptions`, `net.netip.Addr.WithZone.impl`, `net.netip.Addr.Zone.impl`, `net.netip.Addr.addr'`, `net.netip.Addr.fields`, `net.netip.Addr.fieldsUnsealed`, `net.netip.Addr.mk`, `net.netip.Addr.ty` and 118 more
- **G4** (3 rows): changed `net.netip.Addr`, `net.netip.Addr.Is4.impl`, `net.netip.Addr.TypeAssumptions`, `net.netip.Addr.underlying`, `net.netip.Addr.zero_val`, `net.netip.Assumptions`, `net.netip.ParseAddr.impl`, `net.netip.addrDetail`, `net.netip.addrDetail.TypeAssumptions`, `net.netip.addrDetail.underlying`, `net.netip.addrDetail.zero_val`, `net.netip.parseAddrError`, `net.netip.parseAddrError.TypeAssumptions`, `net.netip.parseAddrError.underlying` and 5 more; new `net.netip.Addr.As16.impl`, `net.netip.Addr.Is6.impl`, `net.netip.Addr.WithZone.impl`, `net.netip.Addr.Zone.impl`, `net.netip.Addr.addr'`, `net.netip.Addr.fields`, `net.netip.Addr.fieldsUnsealed`, `net.netip.Addr.mk`, `net.netip.Addr.z'`, `net.netip.AddrFrom16`, `net.netip.AddrFrom16.impl`, `net.netip.AddrFrom4`, `net.netip.AddrFrom4.impl`, `net.netip.IPv6Unspecified` and 51 more; gone `net.netip.Addr.nonempty_type`, `net.netip.addrDetail.nonempty_type`, `net.netip.parseAddrError.nonempty_type`, `net.netip.uint128.nonempty_type`
- **G5** (3 rows): changed `net.netip.Addr`, `net.netip.Addr.Is4.impl`, `net.netip.Addr.TypeAssumptions`, `net.netip.Addr.underlying`, `net.netip.Addr.zero_val`, `net.netip.Assumptions`, `net.netip.ParseAddr.impl`, `net.netip.addrDetail`, `net.netip.addrDetail.TypeAssumptions`, `net.netip.addrDetail.underlying`, `net.netip.addrDetail.zero_val`, `net.netip.isPkgInit_inst`, `net.netip.parseAddrError`, `net.netip.parseAddrError.TypeAssumptions` and 7 more; new `net.netip.Addr.As16.impl`, `net.netip.Addr.Is6.impl`, `net.netip.Addr.WithZone.impl`, `net.netip.Addr.Zone.impl`, `net.netip.Addr.addr'`, `net.netip.Addr.fields`, `net.netip.Addr.fieldsUnsealed`, `net.netip.Addr.mk`, `net.netip.Addr.z'`, `net.netip.AddrFrom16`, `net.netip.AddrFrom16.impl`, `net.netip.AddrFrom4`, `net.netip.AddrFrom4.impl`, `net.netip.IPv6Unspecified` and 70 more; gone `net.netip.Addr.nonempty_type`, `net.netip.addrDetail.nonempty_type`, `net.netip.parseAddrError.nonempty_type`, `net.netip.uint128.nonempty_type`
- **G6** (2 rows): changed `net.isPkgInit_inst`, `net.netip.isPkgInit_inst`, `net.url.isPkgInit_inst`; new `net.netip.addrDetail`, `net.netip.addrDetail.addrDetail_typed_pointsto`, `net.netip.addrDetail.addrDetail_typed_pointsto._proof_1`, `net.netip.addrDetail.addrDetail_typed_pointsto._proof_2`, `net.netip.addrDetail.addrDetail_typed_pointsto._proof_3`, `net.netip.addrDetail.isV6'`, `net.netip.addrDetail.mk`, `net.netip.addrDetail.ty`, `net.netip.addrDetail.zero_val`, `net.netip.addrDetail.zoneV6'`, `net.netip.netipInit`, `net.netip.uint128.uint128_typed_pointsto._proof_4`, `net.netip.z0`, `net.netip.z4` and 21 more
- **G7** (1 rows): changed `net.Assumptions`, `net.Dialer.TypeAssumptions`, `net.Resolver.TypeAssumptions`, `net.TCPAddr.TypeAssumptions`, `net.UDPAddr.TypeAssumptions`, `net.UDPConn.TypeAssumptions`, `net.addrPortUDPAddr.TypeAssumptions`, `net.isPkgInit_inst`, `net.netip.Addr`, `net.netip.Addr.Is4.impl`, `net.netip.Addr.TypeAssumptions`, `net.netip.Addr.underlying`, `net.netip.Addr.zero_val`, `net.netip.Assumptions` and 15 more; new `net.ParseIP`, `net.ParseIP.impl`, `net.netip.Addr.As16.impl`, `net.netip.Addr.Is6.impl`, `net.netip.Addr.WithZone.impl`, `net.netip.Addr.Zone.impl`, `net.netip.Addr.addr'`, `net.netip.Addr.fields`, `net.netip.Addr.fieldsUnsealed`, `net.netip.Addr.mk`, `net.netip.Addr.z'`, `net.netip.AddrFrom16`, `net.netip.AddrFrom16.impl`, `net.netip.AddrFrom4` and 76 more; gone `net.netip.Addr.nonempty_type`, `net.netip.addrDetail.nonempty_type`, `net.netip.parseAddrError.nonempty_type`, `net.netip.uint128.nonempty_type`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `AlarmMember.String.implOk` | 13132131710591228659 | 3761105278646552051 | 6085346218037629584 | step 3, step 4, step 6 | G1 |
| `EtcdServer.leaseTimeToLive.implOk` | 18130449003860852791 | 15886693155255865767 | 16077723031170991602 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 17651162845914530015 | 1624759824303653615 | 17077504532682111246 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 5332483913843688431 | 9477607472001415067 | 3508006356444633444 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 9580968151088025921 | 18200858719533614621 | 1277458319465066472 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 16977592500022366921 | 15315742769529734087 | 2748451850704218204 | step 3, step 4, step 6 | G2 |
| `Perennial.net.http.Serve.wp_proof` | 5944495674604573310 | 3121869474719826618 | 15307547161486596855 | step 3, step 4, step 6 | G1 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 16432786542499822518 | 5504858328782146550 | 16528736855349804691 | step 3, step 4, step 6 | G1 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 11921610110278465448 | 14345869626786144176 | 16225668411149490563 | step 3, step 4, step 6 | G1 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 10360708498597464994 | 6136645990545816698 | 8856381987234150713 | step 3, step 4, step 6 | G1 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 6381992131827779149 | 17817404186419785553 | 17132179383399796374 | step 3, step 4, step 6 | G1 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 11054810624879825651 | 17004339909372446731 | 627478154883668320 | step 3, step 4, step 6 | G1 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 16174123613574068842 | 10182753896526142698 | 15502917905779729937 | step 3, step 4, step 6 | G1 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 3766421427475558710 | 6831720949776276518 | 16283028863002541809 | step 3, step 4, step 6 | G1 |
| `RangeRequest.String.implOk` | 14487534524726045282 | 2549680409619864622 | 17997882201597150477 | step 3, step 4, step 6 | G1 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 531516995147784486 | 13729448640585540958 | 7688275949617517438 | step 2, step 3, step 4, step 6 | G1 |
| `auth.newTokenProviderJWT.implOk` | 9546776871580429432 | 8005391933225266820 | 14092968108683696556 | step 2, step 3, step 4, step 6 | G1 |
| `auth.redactToken.implOk` | 4688156568222745644 | 12269557138903424052 | 725963625955358010 | step 2, step 3, step 4, step 6 | G1 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 9618274921941190828 | 3129425590176233267 | 16521073469659199105 | step 6 | G6 |
| `bootstrap.wp_proofOne` | 18057228131532375171 | 14072641321672137515 | 1457098770403052590 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `bootstrap.wp_proofRestart` | 7117738041753327163 | 4806282920697439791 | 2915558688875387274 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `bootstrap.wp_proofUnserved` | 4792349865544777174 | 13208561477904448178 | 2599179574030442951 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `bootstrap.wp_proof_dist` | 15681230050967453483 | 12767853237959740091 | 956438316089108106 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `bridge.New.wp_proof` | 2690803013896084283 | 11087446599022171321 | 4067844249157033276 | step 3, step 4, step 6 | G3 |
| `bridge.bridge.Blackhole.wp_proof` | 12061653664721529604 | 8200666926217917854 | 13080714944805011235 | step 3, step 4, step 6 | G3 |
| `bridge.bridge.DropConnections.wp_proof` | 5801526381083720210 | 2537720330811057756 | 2837612653841374841 | step 3, step 4, step 6 | G3 |
| `bridge.bridge.Unblackhole.wp_proof` | 1915334970092992472 | 4514880094672883106 | 8846362188938644603 | step 3, step 4, step 6 | G3 |
| `context.WithCancelValCtx.wp_core` | 9364277319306756017 | 11098392481285828470 | 6819923242373041634 | step 6 | G6 |
| `grpc.ClientConn.Invoke.wp_proof` | 13549161188402747451 | 16795953316231219179 | 301250863826748276 | step 3, step 4, step 6 | G1 |
| `grpc.ClientConn.NewStream.wp_proof` | 17536239908864110540 | 14935741877780753604 | 5581008576933810191 | step 3, step 4, step 6 | G1 |
| `grpc.Server.Serve.wp_proof` | 16164459346093195984 | 7275620797816565516 | 5892667497110878501 | step 3, step 4, step 6 | G1 |
| `grpc.WithKeepaliveParams.wp_proof` | 13961976759691471160 | 16936414237239837836 | 9101907406225433703 | step 3, step 4, step 6 | G1 |
| `grpc_prometheus.NewServerMetrics.implOk` | 9461218027439926713 | 1745356618624843327 | 11787197104568861523 | step 3, step 4, step 6 | G2 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 12723883827279477488 | 3053271541120362806 | 3920572991055718794 | step 3, step 4, step 6 | G2 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 16062998384118242542 | 11110715366137097656 | 12143517909375278204 | step 3, step 4, step 6 | G2 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 3602417206271214652 | 858676523487351798 | 440551053087965718 | step 3, step 4, step 6 | G2 |
| `http.ClientGet_implOk` | 15597285840398964118 | 2358948740958542974 | 5864680375260456028 | envis, step 3, step 4, step 6 | G1 |
| `http.CloseIdleConnections_implOk` | 10389800801006847185 | 13864370825215022387 | 68145361265005984 | step 3, step 4, step 6 | G2 |
| `http.Error_implOk` | 6812904375809850120 | 17141935048674784282 | 13235071689178650205 | step 3, step 4, step 6 | G2 |
| `http.Flush_implOk` | 15019792478285350014 | 14486973750821395800 | 16503819175077627063 | step 3, step 4, step 6 | G2 |
| `http.HandleFunc_implOk` | 5889962653617593640 | 9813350306460835034 | 16003455084151820841 | step 3, step 4, step 6 | G2 |
| `http.Handle_implOk` | 1352140468093220014 | 11228537520370882888 | 11062243522039852051 | step 3, step 4, step 6 | G2 |
| `http.NewRequest_implOk` | 13349670718405761632 | 778191931257371410 | 8397372646747867689 | step 3, step 4, step 6 | G2 |
| `http.NewServeMux_implOk` | 3581027086455644903 | 14258114402433517145 | 524559886369833410 | step 3, step 4, step 6 | G2 |
| `http.ReqBodyClose_implOk` | 8861965977696991346 | 3037390098594271184 | 238673616795492135 | step 3, step 4, step 6 | G2 |
| `http.ReqContext_implOk` | 18247429132508121246 | 259967162939202464 | 13514635636075135451 | step 3, step 4, step 6 | G2 |
| `http.RespCloseAny_implOk` | 5209466531449455537 | 186887490172132115 | 4780991306673503648 | step 3, step 4, step 6 | G2 |
| `http.RespClose_implOk` | 8877135319667371101 | 5686922801113338459 | 17857465604641486220 | step 3, step 4, step 6 | G2 |
| `http.RespHeader_implOk` | 1315520897949982095 | 13427960593962839993 | 2518100447202806106 | step 3, step 4, step 6 | G2 |
| `http.ServerServe_implOk` | 13077850892749936700 | 3908239447965818358 | new in step 4 |  | G7 |
| `http.URLStringAny_ok` | 4729929153722359476 | 4510740752963955960 | same value |  | G4 |
| `http.URLString_okP` | 7919232115631942826 | 15797792768305904545 | same value |  | G5 |
| `http.WithContext_implOk` | 7771568444479492801 | 18192789884025703815 | 10845737145144528952 | step 3, step 4, step 6 | G2 |
| `http.bodyRead_implOk` | 7213285241472658833 | 13247957017021238775 | 17900473503248323016 | step 3, step 4, step 6 | G2 |
| `http.bodyStreamRead_implOk` | 14924704963024486255 | 11568497539535656749 | 2965608101131106650 | step 3, step 4, step 6 | G2 |
| `http.mux_handlerOk_okP` | 17241772341683622217 | 11990915925455334755 | 14799528792017821068 | step 3, step 4, step 6 | G2 |
| `http.requestTooLarge_implOk` | 6773379027781897923 | 4470380274327023069 | 9801742740040428558 | step 3, step 4, step 6 | G2 |
| `http.respRead_implOk` | 16061507441742278954 | 5467714992923080088 | 2165075321890707451 | step 3, step 4, step 6 | G2 |
| `http.respWriteHeader_implOk` | 4338812100041944932 | 15627887850269829550 | 1888188735064058437 | step 3, step 4, step 6 | G2 |
| `http.respWrite_implOk` | 12966193438716420526 | 9521142280175852396 | 10927345350406869843 | step 3, step 4, step 6 | G2 |
| `leasehttp.ClientDo.implOk` | 13047617558878468769 | 7957212947905707661 | 6638484440092159551 | envis, step 3, step 4, step 6 | G1 |
| `membership.RaftCluster.String.implOk` | 8275005331830406 | 15326938452498422166 | 18440826662396074958 | step 2, step 3, step 4, step 6 | G1 |
| `netutil.normalizeHost.implOk` | 6014640603078064939 | 11013085934136589835 | 3304702829521460967 | step 2, step 3, step 4, step 6 | G1 |
| `otelgrpc.NewServerHandler.implOk` | 3094601054629542803 | 9224760307686370645 | 8160916680706944249 | step 3, step 4, step 6 | G2 |
| `pbTxnRequestT_reg` | 4057000623833838329 | 15898968981435388663 | 7180008609763450304 | step 2, step 3, step 4, step 6 | G2 |
| `probing.NewHandler.implOk` | 3212883428237051436 | 14536241248104075028 | 16704873578984039271 | step 3, step 4, step 6 | G1 |
| `rafthttp.addPeerToProber.implOk` | 11838521732957438290 | 13816695816588578602 | 8456806116546278086 | step 2, step 3, step 4, step 5b, step 6 | G1 |
| `snap.NewMessage.implOk` | 6050669960707220166 | 5248038768526442998 | 10346254419675795133 | step 2, step 6 | G4 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 12593827822508480730 | 6447756838070185573 | 16478644192490012016 | step 2, step 6 | G5 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 13248615654261428020 | 16701375457283656188 | 14479187192667257339 | step 2, step 6 | G4 |
| `storage.NewBackendQuota.wp_proof` | 6586687207438028172 | 12180794701022469120 | 16144900591664362210 | step 2, step 3, step 4, step 5b, step 6 | G1 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 10998173890728129512 | 10328662371824177274 | 50877023101937197 | step 2, step 3, step 4, step 6 | G2 |
| `streamKeyFromCtx.implOk` | 12345792553543402757 | 18351369159202192191 | 3634945831926353652 | step 2, step 3, step 4, step 6 | G2 |
| `transport.NewTimeoutTransport.implOk` | 6771201061399369079 | 4071400068226001219 | 10802138203401624622 | envis, step 2, step 3, step 4, step 5b, step 6 | G1 |
| `txn.WarnOfExpensiveRequest.implOk` | 12985894328147119109 | 13732806611694233513 | 5904116697800232573 | step 2, step 3, step 4, step 6 | G1 |
| `txn.WarnOfFailedRequest.implOk` | 5095760874827796419 | 5793752829739103031 | 13515798541500889947 | step 2, step 3, step 4, step 6 | G1 |
| `txnRequestStringer.String.implOk` | 1011768731864876123 | 8640505353938545423 | 11524465485098403576 | step 3, step 4, step 6 | G1 |
| `v3rpc.logUnaryRequestStats.implOk` | 14695112971039298813 | 18274066804752078641 | 9936019461428210703 | step 2, step 3, step 4, step 5b, step 6 | G1 |
| `zap.Stack.implOk` | 2962310331837319401 | 16486001982727563650 | 15194480687240530213 | step 2, step 6 | G5 |

## Step 8: p2-su-mlaw (`516c6890b48`, tree `de74b8b6993`)

Against step 7. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.


## Step 9: p2-su-rest (`456f7c8ba3a`, tree `9eb6b0e3f23`)

Against step 8. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.


## Step 10: p2-su-start (`bddbf7c9349`, tree `ce6d02b1484`)

Against step 9. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.


## Step 11: p2-su-batch (`8906fdaa4c0`, tree `9d20d66e988`)

Against step 10. Request: `p2-su-batch/request.md`.
- Collections that differ (27): apply, backend, cache-client, client, compactor-pilot, etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, grpc, k8s, k8s-all-single-process, k8s-compactor, k8s-dist, k8s-robust, lease-served, lease-timing, mvccfull, putget-dist, recipes, robust-scaffold, server, slice, snapshot, txn, v3rpc, watch
- Values that differ from the request, by what moved the row before: 9 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 7 (parseip); 10 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 7 (parseip); 1 by step 7 (parseip); 3 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 7 (parseip); 4 by step 2 (logger), step 7 (parseip). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (9 rows): changed `go_etcd_io.etcd.api.v3.version.isPkgInit_inst`, `go_etcd_io.etcd.client.v3.Assumptions`, `go_etcd_io.etcd.pkg.v3.runtime.FDLimit.impl`, `go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.TypeAssumptions`, `go_etcd_io.etcd.server.v3.etcdserver.hasherAdapter.TypeAssumptions`, `go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter.TypeAssumptions`, `go_uber_org.zap.Logger.TypeAssumptions`; new `go_etcd_io.etcd.api.v3.version.GitSHA`, `go_etcd_io.etcd.client.v3.NewAuthFromAuthClient`, `go_etcd_io.etcd.client.v3.NewAuthFromAuthClient.impl`, `go_etcd_io.etcd.client.v3.NewClusterFromClusterClient`, `go_etcd_io.etcd.client.v3.NewClusterFromClusterClient.impl`, `go_etcd_io.etcd.client.v3.NewCtxClient`, `go_etcd_io.etcd.client.v3.NewCtxClient.impl`, `go_etcd_io.etcd.client.v3.NewKVFromKVClient`, `go_etcd_io.etcd.client.v3.NewKVFromKVClient.impl`, `go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient`, `go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient.impl`, `go_etcd_io.etcd.client.v3.WithZapLogger`, `go_etcd_io.etcd.client.v3.WithZapLogger.impl`, `go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.StopNotify.impl` and 1 more
- **G2** (9 rows): changed `go_uber_org.zap.Logger.TypeAssumptions`; new `go_uber_org.zap.Logger.Sync.impl`
- **G3** (3 rows): changed `go_etcd_io.etcd.client.v3.Assumptions`, `go_uber_org.zap.Logger.TypeAssumptions`; new `go_etcd_io.etcd.client.v3.NewAuthFromAuthClient`, `go_etcd_io.etcd.client.v3.NewAuthFromAuthClient.impl`, `go_etcd_io.etcd.client.v3.NewClusterFromClusterClient`, `go_etcd_io.etcd.client.v3.NewClusterFromClusterClient.impl`, `go_etcd_io.etcd.client.v3.NewCtxClient`, `go_etcd_io.etcd.client.v3.NewCtxClient.impl`, `go_etcd_io.etcd.client.v3.NewKVFromKVClient`, `go_etcd_io.etcd.client.v3.NewKVFromKVClient.impl`, `go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient`, `go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient.impl`, `go_etcd_io.etcd.client.v3.WithZapLogger`, `go_etcd_io.etcd.client.v3.WithZapLogger.impl`, `go_uber_org.zap.Logger.Sync.impl`
- **G4** (3 rows): changed `go_etcd_io.etcd.api.v3.version.isPkgInit_inst`, `go_etcd_io.etcd.client.v3.Assumptions`, `go_uber_org.zap.Logger.TypeAssumptions`; new `go_etcd_io.etcd.api.v3.version.GitSHA`, `go_etcd_io.etcd.client.v3.NewAuthFromAuthClient`, `go_etcd_io.etcd.client.v3.NewAuthFromAuthClient.impl`, `go_etcd_io.etcd.client.v3.NewClusterFromClusterClient`, `go_etcd_io.etcd.client.v3.NewClusterFromClusterClient.impl`, `go_etcd_io.etcd.client.v3.NewCtxClient`, `go_etcd_io.etcd.client.v3.NewCtxClient.impl`, `go_etcd_io.etcd.client.v3.NewKVFromKVClient`, `go_etcd_io.etcd.client.v3.NewKVFromKVClient.impl`, `go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient`, `go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient.impl`, `go_etcd_io.etcd.client.v3.WithZapLogger`, `go_etcd_io.etcd.client.v3.WithZapLogger.impl`, `go_uber_org.zap.Logger.Sync.impl`
- **G5** (2 rows): changed `go_etcd_io.etcd.api.v3.version.isPkgInit_inst`; new `go_etcd_io.etcd.api.v3.version.GitSHA`
- **G6** (2 rows): changed `go_etcd_io.etcd.api.v3.version.isPkgInit_inst`, `go_uber_org.zap.Logger.TypeAssumptions`; new `go_etcd_io.etcd.api.v3.version.GitSHA`, `go_uber_org.zap.Logger.Sync.impl`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 15886693155255865767 | 7249347554419932100 | 6134071265037617786 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 1624759824303653615 | 9043264469033639140 | 11029736265357233118 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 9477607472001415067 | 113219615960879136 | 377518855944260304 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 18200858719533614621 | 9787826855189715178 | 5015843371957578540 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `Perennial.go_etcd_io.etcd.server.v3.etcdserver.init_0_implOk` | 4927316426272217394 | 17131206467528071885 | same value |  | G5 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 13729448640585540958 | 11127622154986312497 | 9650384377099936574 | step 2, step 3, step 4, step 7 | G2 |
| `auth.newTokenProviderJWT.implOk` | 8005391933225266820 | 2053073921639994087 | 5819004379432617328 | step 2, step 3, step 4, step 7 | G2 |
| `auth.redactToken.implOk` | 12269557138903424052 | 7154132159799386223 | 16901827188423661712 | step 2, step 3, step 4, step 7 | G2 |
| `bootstrap.wp_proofOne` | 14072641321672137515 | 2244814051374797500 | 18355915858209843438 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `bootstrap.wp_proofRestart` | 4806282920697439791 | 11569940010826378288 | 7027055010940610486 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `bootstrap.wp_proofUnserved` | 13208561477904448178 | 495939162928880205 | 1403525520083733899 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `bootstrap.wp_proof_dist` | 12767853237959740091 | 17963921736912475864 | 16715528928842688498 | envis, step 2, step 3, step 4, step 5b, step 7 | G1 |
| `context.WithCancelValCtx.wp_core` | 11098392481285828470 | 3260347890443082881 | 16135357122791412266 | step 7 | G5 |
| `membership.RaftCluster.String.implOk` | 15326938452498422166 | 670307891762696422 | 16158048623537938661 | step 2, step 3, step 4, step 7 | G6 |
| `netutil.normalizeHost.implOk` | 11013085934136589835 | 18082904782890706408 | 284354658911948415 | step 2, step 3, step 4, step 7 | G2 |
| `pbTxnRequestT_reg` | 15898968981435388663 | 13974184005739420870 | 2961287647436511631 | step 2, step 3, step 4, step 7 | G3 |
| `rafthttp.addPeerToProber.implOk` | 13816695816588578602 | 18040384141834884690 | 9605064842592964439 | step 2, step 3, step 4, step 5b, step 7 | G6 |
| `snap.NewMessage.implOk` | 5248038768526442998 | 3734400716776823897 | 15228939359065730237 | step 2, step 7 | G2 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 6447756838070185573 | 8804396157268682718 | 1499272204273609801 | step 2, step 7 | G2 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 16701375457283656188 | 3953575149840486175 | 12721072525837349763 | step 2, step 7 | G2 |
| `storage.NewBackendQuota.wp_proof` | 12180794701022469120 | 17936147614546893538 | 2253317866618510823 | step 2, step 3, step 4, step 5b, step 7 | G4 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 10328662371824177274 | 11606548898539951863 | 7266799323290358646 | step 2, step 3, step 4, step 7 | G3 |
| `streamKeyFromCtx.implOk` | 18351369159202192191 | 1626057793909573614 | 106459934492369111 | step 2, step 3, step 4, step 7 | G3 |
| `transport.NewTimeoutTransport.implOk` | 4071400068226001219 | 5877270138327178176 | 14928303272610770286 | envis, step 2, step 3, step 4, step 5b, step 7 | G2 |
| `txn.WarnOfExpensiveRequest.implOk` | 13732806611694233513 | 17279505985636642247 | 14878375669792615884 | step 2, step 3, step 4, step 7 | G4 |
| `txn.WarnOfFailedRequest.implOk` | 5793752829739103031 | 5824496799788385453 | 14171350009106623994 | step 2, step 3, step 4, step 7 | G4 |
| `v3rpc.logUnaryRequestStats.implOk` | 18274066804752078641 | 13275095208636105686 | 11466781649312983623 | step 2, step 3, step 4, step 5b, step 7 | G1 |
| `zap.Stack.implOk` | 16486001982727563650 | 4568676441950676905 | 17435223875946454442 | step 2, step 7 | G2 |

## Step 12: p2-su-close (`0c441a18d8e`, tree `79414816306`)

Against step 11. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.


## Step 13: p2-su-v3c (`db235f8a821`, tree `bdde89ec7c7`)

Against step 12. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.


## Step 14: p2-su-lisnone (`4fe3bbf0671`, tree `b2ecaaca4e4`)

Against step 13. Request: `p2-su-lisnone/request.md` (no rows of its own).
No row moves, no collection differs.
The branch's axiom `http.ServerServe_noConn_implOk` is in the tree, with the branch's text, but no result reaches it: it is no row until something uses it.

## Step 15: p2-su-http1 (`02c88e8b62e`, tree `87b8b33adb2`)

Against step 14. Request: `p2-su-http1/request.md` (names) and its `gates.log` (values).
- Collections that differ (21): apply, cache-client, client, etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, grpc, httpdriver, k8s-all-single-process, k8s-dist, k8s-robust, lease-served, lease-timing, putget-dist, quepaxa, robust-scaffold, server, slice, snapshot, v3rpc
- Not in the request because an earlier step introduces them: `http.ServerServe_implOk` (step 4)
- In the request, but an earlier step (or this one) removes them: `http.Serve_implOk` (step 4)
- Values that differ from the request, by what moved the row before: 9 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 7 (parseip), step 11 (batch); 2 by envis (landed), step 3 (listenconfig), step 4 (serve-fix), step 7 (parseip); 31 by step 3 (listenconfig), step 4 (serve-fix), step 7 (parseip); 3 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 7 (parseip), step 11 (batch); 3 by step 2 (logger), step 7 (parseip), step 11 (batch); 3 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 7 (parseip), step 11 (batch). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (24 rows): changed `bufio.ReadWriter.TypeAssumptions`, `bufio.Reader.TypeAssumptions`, `net.http.Assumptions`; new `bufio.Reader.ReadLine.impl`
- **G2** (16 rows): changed `bufio.ReadWriter.TypeAssumptions`, `bufio.Reader.TypeAssumptions`, `bufio.isPkgInit_inst`, `net.http.Assumptions`, `net.http.isPkgInit_inst`; new `bufio.Reader.ReadLine.impl`, `bufio.bufioInit`
- **G3** (7 rows): changed `bufio.ReadWriter.TypeAssumptions`, `bufio.Reader.TypeAssumptions`, `bufio.isPkgInit_inst`; new `EtcdGrove.errorsNewVar`, `EtcdGrove.errorsNewVarInit._proof_1`, `bufio.Reader.ReadLine.impl`, `bufio.bufioInit`
- **G4** (2 rows): changed `bufio.ReadWriter.TypeAssumptions`, `bufio.Reader.TypeAssumptions`; new `bufio.Reader.ReadLine.impl`
- **G5** (2 rows): changed `bufio.ReadWriter.TypeAssumptions`, `bufio.Reader.TypeAssumptions`, `bufio.isPkgInit_inst`; new `bufio.Reader.ReadLine.impl`, `bufio.bufioInit`
- **G6** (1 rows): changed `bufio.ReadWriter.TypeAssumptions`, `bufio.Reader.TypeAssumptions`, `bufio.isPkgInit_inst`, `net.http.Assumptions`; new `EtcdGrove.errorsNewVar`, `EtcdGrove.errorsNewVarInit._proof_1`, `bufio.Reader.ReadLine.impl`, `bufio.bufioInit`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 7249347554419932100 | 3294373598087937050 | 3327562866588751969 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 9043264469033639140 | 10932488166922546750 | 7988130902198989621 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `EtcdServer.monitorClusterVersions.implOk` | 113219615960879136 | 9521422903544210242 | 17321549292429761119 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `EtcdServer.monitorStorageVersion.implOk` | 9787826855189715178 | 15320791658565279116 | 5568705569407332595 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 15315742769529734087 | 2864131983413829033 | 6913933735631910888 | step 3, step 4, step 7 | G6 |
| `Perennial.net.http.Serve.wp_proof` | 3121869474719826618 | 11253735708313626079 | 11671925212817759072 | step 3, step 4, step 7 | G2 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 5504858328782146550 | 14764115155198612599 | 9781724677739541648 | step 3, step 4, step 7 | G2 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 14345869626786144176 | 18425058656265104282 | 16611190638287381657 | step 3, step 4, step 7 | G3 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 6136645990545816698 | 16306527930894257704 | 1794930874570080619 | step 3, step 4, step 7 | G3 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 17817404186419785553 | 5752547300933780655 | 14453508764898688228 | step 3, step 4, step 7 | G3 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 17004339909372446731 | 10117699004313112221 | 13086667217634971706 | step 3, step 4, step 7 | G3 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 10182753896526142698 | 13529132708344992872 | 16463274411945232939 | step 3, step 4, step 7 | G3 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 6831720949776276518 | 13114400640956585540 | 14990276447679674323 | step 3, step 4, step 7 | G3 |
| `bootstrap.wp_proofOne` | 2244814051374797500 | 14679215402026292194 | 2118530573060451497 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `bootstrap.wp_proofRestart` | 11569940010826378288 | 6718371816839099030 | 12131469545412688853 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `bootstrap.wp_proofUnserved` | 495939162928880205 | 8688964960123407059 | 13786815961468820348 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `bootstrap.wp_proof_dist` | 17963921736912475864 | 4040014678707160298 | 10704941227834291041 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `http.ClientGet_implOk` | 2358948740958542974 | 18412519781499927485 | 11081952286984689203 | envis, step 3, step 4, step 7 | G2 |
| `http.CloseIdleConnections_implOk` | 13864370825215022387 | 10149301308817145385 | 14963815790631839997 | step 3, step 4, step 7 | G1 |
| `http.Error_implOk` | 17141935048674784282 | 12737884237277592564 | 17638279627474871588 | step 3, step 4, step 7 | G1 |
| `http.Flush_implOk` | 14486973750821395800 | 14703564004530202934 | 15967692082171267954 | step 3, step 4, step 7 | G1 |
| `http.HandleFunc_implOk` | 9813350306460835034 | 7671013852462012336 | 10175055342616893900 | step 3, step 4, step 7 | G1 |
| `http.Handle_implOk` | 11228537520370882888 | 14991266631490360586 | 12555367630055837918 | step 3, step 4, step 7 | G1 |
| `http.NewRequest_implOk` | 778191931257371410 | 13012750112571900464 | 3027414872269762164 | step 3, step 4, step 7 | G1 |
| `http.NewServeMux_implOk` | 14258114402433517145 | 3899338530499762227 | 6079306901696375335 | step 3, step 4, step 7 | G1 |
| `http.ReqBodyClose_implOk` | 3037390098594271184 | 5078527877166561290 | 6405038417001021918 | step 3, step 4, step 7 | G1 |
| `http.ReqContext_implOk` | 259967162939202464 | 3802517163774946714 | 6705393994463630718 | step 3, step 4, step 7 | G1 |
| `http.RespCloseAny_implOk` | 186887490172132115 | 10735402654397419265 | 7201926434476737617 | step 3, step 4, step 7 | G1 |
| `http.RespClose_implOk` | 5686922801113338459 | 5990973538432887609 | 12547068933418075245 | step 3, step 4, step 7 | G1 |
| `http.RespHeader_implOk` | 13427960593962839993 | 11953966893052081059 | 7726237942252450223 | step 3, step 4, step 7 | G1 |
| `http.ServerServe_implOk` | 3908239447965818358 | 3103050518715294564 | new in step 4 |  | G1 |
| `http.WithContext_implOk` | 18192789884025703815 | 6809181070871132417 | 15224364232441128797 | step 3, step 4, step 7 | G1 |
| `http.bodyRead_implOk` | 13247957017021238775 | 2742229411326147361 | 2448922034989615253 | step 3, step 4, step 7 | G1 |
| `http.bodyStreamRead_implOk` | 11568497539535656749 | 12418909607896376899 | 1862410690125076899 | step 3, step 4, step 7 | G1 |
| `http.mux_handlerOk_okP` | 11990915925455334755 | 4262102082422569221 | 12450051200527830669 | step 3, step 4, step 7 | G1 |
| `http.requestTooLarge_implOk` | 4470380274327023069 | 18178197171607817183 | 15071235205770347543 | step 3, step 4, step 7 | G1 |
| `http.respRead_implOk` | 5467714992923080088 | 9201181885837510338 | 16914755013028876466 | step 3, step 4, step 7 | G1 |
| `http.respWriteHeader_implOk` | 15627887850269829550 | 6199288883454352416 | 17979882249957178448 | step 3, step 4, step 7 | G1 |
| `http.respWrite_implOk` | 9521142280175852396 | 9519513118501899162 | 5132283261369082290 | step 3, step 4, step 7 | G1 |
| `leasehttp.ClientDo.implOk` | 7957212947905707661 | 373625114121680646 | 11164211186496528524 | envis, step 3, step 4, step 7 | G2 |
| `otelgrpc.NewServerHandler.implOk` | 9224760307686370645 | 14494994215398526007 | 15462247911349781339 | step 3, step 4, step 7 | G1 |
| `probing.NewHandler.implOk` | 14536241248104075028 | 5744734195216496555 | 15752833407421806088 | step 3, step 4, step 7 | G2 |
| `rafthttp.addPeerToProber.implOk` | 18040384141834884690 | 12344815997082924632 | 10222263558260784779 | step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `snap.NewMessage.implOk` | 3734400716776823897 | 9931877054736451875 | 18206987449675649632 | step 2, step 7, step 11 | G4 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 8804396157268682718 | 2164685971039204864 | 15824491457399231704 | step 2, step 7, step 11 | G3 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 3953575149840486175 | 4145609484991177093 | 1602711685392213778 | step 2, step 7, step 11 | G4 |
| `storage.NewBackendQuota.wp_proof` | 17936147614546893538 | 15917261003805871920 | 12569013808876696209 | step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 11606548898539951863 | 13193282667410317785 | 13627239059943658448 | step 2, step 3, step 4, step 7, step 11 | G1 |
| `transport.NewTimeoutTransport.implOk` | 5877270138327178176 | 4029127134852964870 | 5937470375603671070 | envis, step 2, step 3, step 4, step 5b, step 7, step 11 | G1 |
| `txn.WarnOfExpensiveRequest.implOk` | 17279505985636642247 | 943590947839611978 | 5180543890378212515 | step 2, step 3, step 4, step 7, step 11 | G5 |
| `txn.WarnOfFailedRequest.implOk` | 5824496799788385453 | 15403222125397983792 | 4339833199001109353 | step 2, step 3, step 4, step 7, step 11 | G5 |
| `v3rpc.logUnaryRequestStats.implOk` | 13275095208636105686 | 8630231584199123080 | 11120905573151632452 | step 2, step 3, step 4, step 5b, step 7, step 11 | G2 |

## Step 16: p2-su-maininit (`5784bfa0eb5`, tree `6265de50164`)

Against step 15. Request: `p2-su-maininit/request.md`.
- Collections that differ (19): apply, cache-client, client, etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, grpc, k8s-all-single-process, k8s-dist, k8s-robust, lease-served, lease-timing, putget-dist, robust-scaffold, server, slice, snapshot, v3rpc
- `Perennial.k8s_io.apiserver.pkg.features.init_0_implOk`: this row moves here for the first time, so no earlier step moved it. Against the branch's own measurement, only `bufio.Reader.TypeAssumptions` and `bufio.ReadWriter.TypeAssumptions` differ among the 2590 constants it reaches (and `bufio.Reader.ReadLine.impl` is new): step 15 translates `ReadLine`, and the row reaches `bufio` only since this step.
- Values that differ from the request, by what moved the row before: 8 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 7 (parseip), step 11 (batch), step 15 (http1); 1 by step 3 (listenconfig), step 4 (serve-fix), step 7 (parseip), step 15 (http1); 2 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 7 (parseip), step 11 (batch), step 15 (http1); 1 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 7 (parseip), step 11 (batch), step 15 (http1); 1 by step 15 (http1). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (10 rows): changed `go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.isPkgInit_inst`, `go_opentelemetry_io.otel.metric.Assumptions`, `go_opentelemetry_io.otel.metric.Callback.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Callback.underlying`, `go_opentelemetry_io.otel.metric.Float64Callback`, `go_opentelemetry_io.otel.metric.Float64Callback.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Callback.underlying`, `go_opentelemetry_io.otel.metric.Float64Counter.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Counter.underlying`, `go_opentelemetry_io.otel.metric.Float64Gauge.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Gauge.underlying`, `go_opentelemetry_io.otel.metric.Float64Histogram.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Histogram.underlying`, `go_opentelemetry_io.otel.metric.Float64UpDownCounter.TypeAssumptions` and 23 more; gone `go_opentelemetry_io.otel.metric.Callback`, `go_opentelemetry_io.otel.metric.Callback.nonempty_type`, `go_opentelemetry_io.otel.metric.Callback.zero_val`, `go_opentelemetry_io.otel.metric.Float64Callback.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Callback.zero_val`, `go_opentelemetry_io.otel.metric.Float64Counter`, `go_opentelemetry_io.otel.metric.Float64Counter.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Counter.zero_val`, `go_opentelemetry_io.otel.metric.Float64Gauge`, `go_opentelemetry_io.otel.metric.Float64Gauge.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Gauge.zero_val`, `go_opentelemetry_io.otel.metric.Float64Histogram`, `go_opentelemetry_io.otel.metric.Float64Histogram.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Histogram.zero_val` and 17 more
- **G2** (1 rows): changed `go_opentelemetry_io.otel.metric.Assumptions`, `go_opentelemetry_io.otel.metric.Callback.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Callback.underlying`, `go_opentelemetry_io.otel.metric.Float64Callback`, `go_opentelemetry_io.otel.metric.Float64Callback.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Callback.underlying`, `go_opentelemetry_io.otel.metric.Float64Counter.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Counter.underlying`, `go_opentelemetry_io.otel.metric.Float64Gauge.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Gauge.underlying`, `go_opentelemetry_io.otel.metric.Float64Histogram.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64Histogram.underlying`, `go_opentelemetry_io.otel.metric.Float64UpDownCounter.TypeAssumptions`, `go_opentelemetry_io.otel.metric.Float64UpDownCounter.underlying` and 21 more; gone `go_opentelemetry_io.otel.metric.Callback`, `go_opentelemetry_io.otel.metric.Callback.nonempty_type`, `go_opentelemetry_io.otel.metric.Callback.zero_val`, `go_opentelemetry_io.otel.metric.Float64Callback.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Callback.zero_val`, `go_opentelemetry_io.otel.metric.Float64Counter`, `go_opentelemetry_io.otel.metric.Float64Counter.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Counter.zero_val`, `go_opentelemetry_io.otel.metric.Float64Gauge`, `go_opentelemetry_io.otel.metric.Float64Gauge.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Gauge.zero_val`, `go_opentelemetry_io.otel.metric.Float64Histogram`, `go_opentelemetry_io.otel.metric.Float64Histogram.nonempty_type`, `go_opentelemetry_io.otel.metric.Float64Histogram.zero_val` and 17 more
- **G3** (1 rows): changed `github_com.spf13.pflag.Assumptions`, `github_com.spf13.pflag.ErrorHandling`, `github_com.spf13.pflag.ErrorHandling.TypeAssumptions`, `github_com.spf13.pflag.ErrorHandling.underlying`, `github_com.spf13.pflag.Flag`, `github_com.spf13.pflag.Flag.TypeAssumptions`, `github_com.spf13.pflag.Flag.underlying`, `github_com.spf13.pflag.Flag.zero_val`, `github_com.spf13.pflag.FlagSet`, `github_com.spf13.pflag.FlagSet.TypeAssumptions`, `github_com.spf13.pflag.FlagSet.underlying`, `github_com.spf13.pflag.FlagSet.zero_val`, `github_com.spf13.pflag.NormalizedName.TypeAssumptions`, `github_com.spf13.pflag.NormalizedName.underlying` and 25 more; new `encoding.csv.Assumptions`, `encoding.csv.NewWriter`, `encoding.csv.NewWriter.impl`, `encoding.csv.ParseError`, `encoding.csv.ParseError.TypeAssumptions`, `encoding.csv.ParseError.nonempty_type`, `encoding.csv.ParseError.ty`, `encoding.csv.ParseError.underlying`, `encoding.csv.ParseError.zero_val`, `encoding.csv.Reader`, `encoding.csv.Reader.TypeAssumptions`, `encoding.csv.Reader.nonempty_type`, `encoding.csv.Reader.ty`, `encoding.csv.Reader.underlying` and 259 more; gone `github_com.spf13.pflag.ErrorHandling.nonempty_type`, `github_com.spf13.pflag.ErrorHandling.zero_val`, `github_com.spf13.pflag.Flag.nonempty_type`, `github_com.spf13.pflag.FlagSet.nonempty_type`, `github_com.spf13.pflag.NormalizedName`, `github_com.spf13.pflag.NormalizedName.nonempty_type`, `github_com.spf13.pflag.NormalizedName.zero_val`, `github_com.spf13.pflag.ParseErrorsAllowlist.nonempty_type`, `github_com.spf13.pflag.Value.nonempty_type`, `github_com.spf13.pflag.Value.zero_val`, `github_com.spf13.pflag.boolValue`, `github_com.spf13.pflag.boolValue.nonempty_type`, `github_com.spf13.pflag.boolValue.zero_val`, `github_com.spf13.pflag.durationValue` and 15 more
- **G4** (1 rows): changed `github_com.spf13.pflag.Assumptions`, `github_com.spf13.pflag.ErrorHandling`, `github_com.spf13.pflag.ErrorHandling.TypeAssumptions`, `github_com.spf13.pflag.ErrorHandling.underlying`, `github_com.spf13.pflag.Flag`, `github_com.spf13.pflag.Flag.TypeAssumptions`, `github_com.spf13.pflag.Flag.underlying`, `github_com.spf13.pflag.Flag.zero_val`, `github_com.spf13.pflag.FlagSet`, `github_com.spf13.pflag.FlagSet.TypeAssumptions`, `github_com.spf13.pflag.FlagSet.underlying`, `github_com.spf13.pflag.FlagSet.zero_val`, `github_com.spf13.pflag.NormalizedName.TypeAssumptions`, `github_com.spf13.pflag.NormalizedName.underlying` and 25 more; new `Fs.Cands`, `Fs.Dir`, `Fs.FsState`, `Fs.FsState.mk`, `Fs.Ino`, `Fs.LogEntry`, `Fs.MapDesc`, `Fs.MetaOp`, `Fs.Node`, `Fs.OsChange`, `Fs.OsChangeKind`, `Fs.OsDirFd`, `Fs.OsDirRead`, `Fs.OsFd` and 2184 more; gone `github_com.spf13.pflag.ErrorHandling.nonempty_type`, `github_com.spf13.pflag.ErrorHandling.zero_val`, `github_com.spf13.pflag.Flag.nonempty_type`, `github_com.spf13.pflag.FlagSet.nonempty_type`, `github_com.spf13.pflag.NormalizedName`, `github_com.spf13.pflag.NormalizedName.nonempty_type`, `github_com.spf13.pflag.NormalizedName.zero_val`, `github_com.spf13.pflag.ParseErrorsAllowlist.nonempty_type`, `github_com.spf13.pflag.Value.nonempty_type`, `github_com.spf13.pflag.Value.zero_val`, `github_com.spf13.pflag.boolValue`, `github_com.spf13.pflag.boolValue.nonempty_type`, `github_com.spf13.pflag.boolValue.zero_val`, `github_com.spf13.pflag.durationValue` and 15 more

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 3294373598087937050 | 4234024637554083475 | 682171415404141800 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 10932488166922546750 | 14686223131284890203 | 13307625153459667112 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 9521422903544210242 | 4812641778832900739 | 7419769954146262154 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 15320791658565279116 | 2621515292150236545 | 16466364220140583126 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `Perennial.k8s_io.apiserver.pkg.features.init_0_implOk` | 13948739998502420798 | 8898837239597764917 | 7267290353754824063 | step 15 | G4 |
| `bootstrap.wp_proofOne` | 14679215402026292194 | 2482037652455221687 | 4334184121970175644 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `bootstrap.wp_proofRestart` | 6718371816839099030 | 8851264965352359975 | 15652286398415048320 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `bootstrap.wp_proofUnserved` | 8688964960123407059 | 14617513860373991862 | 3024986329235982121 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `bootstrap.wp_proof_dist` | 4040014678707160298 | 10760947347881200487 | 590280268823591844 | envis, step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `otelgrpc.NewServerHandler.implOk` | 14494994215398526007 | 18427310648863272198 | 2767289545042850681 | step 3, step 4, step 7, step 15 | G2 |
| `storage.NewBackendQuota.wp_proof` | 15917261003805871920 | 1305435462292032037 | 5392127012439197756 | step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 13193282667410317785 | 2777787124864497050 | 5279194955172745166 | step 2, step 3, step 4, step 7, step 11, step 15 | G3 |
| `v3rpc.logUnaryRequestStats.implOk` | 8630231584199123080 | 11016940735254600557 | 13742553361516634541 | step 2, step 3, step 4, step 5b, step 7, step 11, step 15 | G1 |

## Step 18: p2-su-omit2 (`51db411bbcd`, tree `03cc6734ddb`)

Against step 16. Request: packet, part 4, values from `p2-su-omit/gates-omit2.log`.
- Collections that differ (28): apply, cache-client, client, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, k8s, k8s-all-single-process, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, putget-dist, quepaxa, recipes, robust-scaffold, server, slice, snapshot, txn, v3rpc, watch
- Not in the request because an earlier step introduces them: `http.ServerServe_implOk` (step 4)
- In the request, but an earlier step (or this one) removes them: `http.Serve_implOk` (step 4)
- **In the request, not moved here**: `Perennial.k8s_io.apiserver.pkg.features.init_0_implOk`: step 16 moved it already, and this step adds nothing to it
- Values that differ from the request, by what moved the row before: 11 by step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip); 8 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1), step 16 (maininit); 5 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip), step 11 (batch); 1 by step 6 (cfg), step 7 (parseip); 1 by step 6 (cfg), step 7 (parseip), step 11 (batch); 2 by envis (landed), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip), step 15 (http1); 27 by step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip), step 15 (http1); 1 by step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip), step 15 (http1), step 16 (maininit); 1 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1); 2 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1), step 16 (maininit); 1 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1), step 16 (maininit); 1 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 5b (timeoutconn), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1); 2 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (23 rows): changed `mime.multipart.Assumptions`; new `mime.quotedprintable.Assumptions`, `mime.quotedprintable.Reader`, `mime.quotedprintable.Reader.TypeAssumptions`, `mime.quotedprintable.Reader.nonempty_type`, `mime.quotedprintable.Reader.ty`, `mime.quotedprintable.Reader.underlying`, `mime.quotedprintable.Reader.zero_val`, `mime.quotedprintable.Writer`, `mime.quotedprintable.Writer.TypeAssumptions`, `mime.quotedprintable.Writer.nonempty_type`, `mime.quotedprintable.Writer.ty`, `mime.quotedprintable.Writer.underlying`, `mime.quotedprintable.Writer.zero_val`
- **G2** (18 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.grpcsync.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.grpc_is_pkg_init_inst`, `google_golang_org.grpc.internal.grpcsync.Assumptions`; new `google_golang_org.grpc.internal.buffer.Assumptions`, `google_golang_org.grpc.internal.buffer.Unbounded`, `google_golang_org.grpc.internal.buffer.Unbounded.TypeAssumptions`, `google_golang_org.grpc.internal.buffer.Unbounded.nonempty_type`, `google_golang_org.grpc.internal.buffer.Unbounded.ty`, `google_golang_org.grpc.internal.buffer.Unbounded.underlying`, `google_golang_org.grpc.internal.buffer.Unbounded.zero_val`, `google_golang_org.grpc.internal.buffer.isPkgInit_inst`, `pkg_id.google_golang_org.grpc.internal.buffer`
- **G3** (10 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.grpcsync.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.grpc_is_pkg_init_inst`, `google_golang_org.grpc.internal.grpcsync.Assumptions`, `mime.multipart.Assumptions`, `mime.multipart.isPkgInit_inst`; new `google_golang_org.grpc.internal.buffer.Assumptions`, `google_golang_org.grpc.internal.buffer.Unbounded`, `google_golang_org.grpc.internal.buffer.Unbounded.TypeAssumptions`, `google_golang_org.grpc.internal.buffer.Unbounded.nonempty_type`, `google_golang_org.grpc.internal.buffer.Unbounded.ty`, `google_golang_org.grpc.internal.buffer.Unbounded.underlying`, `google_golang_org.grpc.internal.buffer.Unbounded.zero_val`, `google_golang_org.grpc.internal.buffer.isPkgInit_inst`, `mime.quotedprintable.Assumptions`, `mime.quotedprintable.Reader`, `mime.quotedprintable.Reader.TypeAssumptions`, `mime.quotedprintable.Reader.nonempty_type`, `mime.quotedprintable.Reader.ty`, `mime.quotedprintable.Reader.underlying` and 10 more
- **G4** (6 rows): changed `google_golang_org.grpc.internal.grpcsync.Assumptions`; new `google_golang_org.grpc.internal.buffer.Assumptions`, `google_golang_org.grpc.internal.buffer.Unbounded`, `google_golang_org.grpc.internal.buffer.Unbounded.TypeAssumptions`, `google_golang_org.grpc.internal.buffer.Unbounded.nonempty_type`, `google_golang_org.grpc.internal.buffer.Unbounded.ty`, `google_golang_org.grpc.internal.buffer.Unbounded.underlying`, `google_golang_org.grpc.internal.buffer.Unbounded.zero_val`
- **G5** (4 rows): changed `mime.multipart.Assumptions`, `mime.multipart.isPkgInit_inst`; new `mime.quotedprintable.Assumptions`, `mime.quotedprintable.Reader`, `mime.quotedprintable.Reader.TypeAssumptions`, `mime.quotedprintable.Reader.nonempty_type`, `mime.quotedprintable.Reader.ty`, `mime.quotedprintable.Reader.underlying`, `mime.quotedprintable.Reader.zero_val`, `mime.quotedprintable.Writer`, `mime.quotedprintable.Writer.TypeAssumptions`, `mime.quotedprintable.Writer.nonempty_type`, `mime.quotedprintable.Writer.ty`, `mime.quotedprintable.Writer.underlying`, `mime.quotedprintable.Writer.zero_val`, `mime.quotedprintable.isPkgInit_inst` and 1 more
- **G6** (2 rows): changed `go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.grpcsync.isPkgInit_inst`, `go_etcd_io.etcd.cache.v3.grpc_is_pkg_init_inst`; new `google_golang_org.grpc.internal.buffer.isPkgInit_inst`, `pkg_id.google_golang_org.grpc.internal.buffer`
- **G7** (1 rows): changed `google_golang_org.grpc.internal.grpcsync.Assumptions`, `mime.multipart.Assumptions`; new `google_golang_org.grpc.internal.buffer.Assumptions`, `google_golang_org.grpc.internal.buffer.Unbounded`, `google_golang_org.grpc.internal.buffer.Unbounded.TypeAssumptions`, `google_golang_org.grpc.internal.buffer.Unbounded.nonempty_type`, `google_golang_org.grpc.internal.buffer.Unbounded.ty`, `google_golang_org.grpc.internal.buffer.Unbounded.underlying`, `google_golang_org.grpc.internal.buffer.Unbounded.zero_val`, `mime.quotedprintable.Assumptions`, `mime.quotedprintable.Reader`, `mime.quotedprintable.Reader.TypeAssumptions`, `mime.quotedprintable.Reader.nonempty_type`, `mime.quotedprintable.Reader.ty`, `mime.quotedprintable.Reader.underlying`, `mime.quotedprintable.Reader.zero_val` and 6 more

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `AlarmMember.String.implOk` | 3761105278646552051 | 4477392859199369560 | 17993691136084339967 | step 3, step 4, step 6, step 7 | G2 |
| `EtcdServer.leaseTimeToLive.implOk` | 4234024637554083475 | 5880424604739542999 | 2755181190003397570 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 14686223131284890203 | 9080033016119747 | 5450120592316508682 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `EtcdServer.monitorClusterVersions.implOk` | 4812641778832900739 | 12427895103716323879 | 5412350957990661568 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `EtcdServer.monitorStorageVersion.implOk` | 2621515292150236545 | 404818738512173721 | 11599166001062550208 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 18425058656265104282 | 3170533172004454933 | 2749311499061076300 | step 3, step 4, step 6, step 7, step 15 | G2 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 16306527930894257704 | 15081661366382204875 | 15910851340573514434 | step 3, step 4, step 6, step 7, step 15 | G2 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 5752547300933780655 | 14653016910268556236 | 12211396465087761521 | step 3, step 4, step 6, step 7, step 15 | G2 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 10117699004313112221 | 16221402421837235370 | 1315876860708506047 | step 3, step 4, step 6, step 7, step 15 | G2 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 13529132708344992872 | 12348847231371062223 | 17842823014666309894 | step 3, step 4, step 6, step 7, step 15 | G2 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 13114400640956585540 | 5715647910343828779 | 530849644639061478 | step 3, step 4, step 6, step 7, step 15 | G2 |
| `RangeRequest.String.implOk` | 2549680409619864622 | 18379497348917714197 | 16866500846595945598 | step 3, step 4, step 6, step 7 | G2 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 11127622154986312497 | 9863223606820421094 | 6040850305817885585 | step 2, step 3, step 4, step 6, step 7, step 11 | G2 |
| `auth.newTokenProviderJWT.implOk` | 2053073921639994087 | 8512023361807996864 | 5679308134456707079 | step 2, step 3, step 4, step 6, step 7, step 11 | G2 |
| `auth.redactToken.implOk` | 7154132159799386223 | 14868774425776365184 | 11305888218430890693 | step 2, step 3, step 4, step 6, step 7, step 11 | G2 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 3129425590176233267 | 11939258364716708831 | 2691077699270655130 | step 6, step 7 | G6 |
| `bootstrap.wp_proofOne` | 2482037652455221687 | 17204874639238552015 | 6864609852016222866 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `bootstrap.wp_proofRestart` | 8851264965352359975 | 4462580469671092711 | 16195851342195438354 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `bootstrap.wp_proofUnserved` | 14617513860373991862 | 7420491380322681066 | 15243679674857477099 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `bootstrap.wp_proof_dist` | 10760947347881200487 | 6282075809244646715 | 2376863840162408506 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `context.WithCancelValCtx.wp_core` | 3260347890443082881 | 6486732128234150457 | 6521349443730244965 | step 6, step 7, step 11 | G6 |
| `grpc.ClientConn.Invoke.wp_proof` | 16795953316231219179 | 14760369635122621824 | 9214209424757124759 | step 3, step 4, step 6, step 7 | G2 |
| `grpc.ClientConn.NewStream.wp_proof` | 14935741877780753604 | 11538766987355553263 | 2532341954857191812 | step 3, step 4, step 6, step 7 | G2 |
| `grpc.Server.Serve.wp_proof` | 7275620797816565516 | 4908101604158869631 | 17589410874573513826 | step 3, step 4, step 6, step 7 | G2 |
| `grpc.WithKeepaliveParams.wp_proof` | 16936414237239837836 | 5558165941938907499 | 7995307905180517768 | step 3, step 4, step 6, step 7 | G2 |
| `grpc_prometheus.NewServerMetrics.implOk` | 1745356618624843327 | 17380577959222196444 | 13213058635268323670 | step 3, step 4, step 6, step 7 | G4 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 3053271541120362806 | 1301658946964351733 | 13823992362435312087 | step 3, step 4, step 6, step 7 | G4 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 11110715366137097656 | 6698884773967780603 | 16781464785818931313 | step 3, step 4, step 6, step 7 | G4 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 858676523487351798 | 9153223570762679477 | 463744488191524831 | step 3, step 4, step 6, step 7 | G4 |
| `http.ClientGet_implOk` | 18412519781499927485 | 5511319257238719938 | 7276616812946098307 | envis, step 3, step 4, step 6, step 7, step 15 | G5 |
| `http.CloseIdleConnections_implOk` | 10149301308817145385 | 10702443811376129917 | 17552661154082736054 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.Error_implOk` | 12737884237277592564 | 4074195260244209176 | 3516540384048218459 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.Flush_implOk` | 14703564004530202934 | 1110614832443113186 | 8851070938295655021 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.HandleFunc_implOk` | 7671013852462012336 | 15796521534012384352 | 10268369224412809803 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.Handle_implOk` | 14991266631490360586 | 252293773679712610 | 5463906521088728221 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.NewRequest_implOk` | 13012750112571900464 | 721835359299829600 | 12021389551968255755 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.NewServeMux_implOk` | 3899338530499762227 | 11978335011939119835 | 14914913999101514404 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.ReqBodyClose_implOk` | 5078527877166561290 | 6634192092268080798 | 9542347317208087089 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.ReqContext_implOk` | 3802517163774946714 | 1384606188373664910 | 8643754539675855089 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.RespCloseAny_implOk` | 10735402654397419265 | 16563238873896551645 | 14834173801106264958 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.RespClose_implOk` | 5990973538432887609 | 3026692283649376089 | 6004519871767323458 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.RespHeader_implOk` | 11953966893052081059 | 18043766152287015 | 11867158369538682360 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.ServerServe_implOk` | 3103050518715294564 | 2912294889307320808 | new in step 4 |  | G1 |
| `http.WithContext_implOk` | 6809181070871132417 | 15339419279847540961 | 3779367863733127350 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.bodyRead_implOk` | 2742229411326147361 | 15458483954926395533 | 8013867657401711594 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.bodyStreamRead_implOk` | 12418909607896376899 | 6834432214575018491 | 13546662551908732848 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.mux_handlerOk_okP` | 4262102082422569221 | 16120915332149371169 | 8286342312910739170 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.requestTooLarge_implOk` | 18178197171607817183 | 3684458351572345767 | 8940570334906079672 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.respRead_implOk` | 9201181885837510338 | 10951211198641926202 | 8556498510636326457 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.respWriteHeader_implOk` | 6199288883454352416 | 10713527539120142568 | 581670005748671679 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `http.respWrite_implOk` | 9519513118501899162 | 12652934929394600206 | 7805939628574056989 | step 3, step 4, step 6, step 7, step 15 | G1 |
| `leasehttp.ClientDo.implOk` | 373625114121680646 | 4030612333374706393 | 9307936750351533524 | envis, step 3, step 4, step 6, step 7, step 15 | G5 |
| `otelgrpc.NewServerHandler.implOk` | 18427310648863272198 | 18347153673046439078 | 13775993178567933787 | step 3, step 4, step 6, step 7, step 15, step 16 | G1 |
| `pbTxnRequestT_reg` | 13974184005739420870 | 2508883264378944489 | 12971543296267819617 | step 2, step 3, step 4, step 6, step 7, step 11 | G4 |
| `probing.NewHandler.implOk` | 5744734195216496555 | 4752498372422795120 | 16531961717900196900 | step 3, step 4, step 6, step 7, step 15 | G5 |
| `rafthttp.addPeerToProber.implOk` | 12344815997082924632 | 12917788265850231547 | 10792366647474888309 | step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15 | G5 |
| `storage.NewBackendQuota.wp_proof` | 1305435462292032037 | 14543039856650613601 | 16633120891768760966 | step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 2777787124864497050 | 2683656942709428193 | 7018051514064647813 | step 2, step 3, step 4, step 6, step 7, step 11, step 15, step 16 | G7 |
| `streamKeyFromCtx.implOk` | 1626057793909573614 | 12736826913827151205 | 6057298468623327485 | step 2, step 3, step 4, step 6, step 7, step 11 | G4 |
| `transport.NewTimeoutTransport.implOk` | 4029127134852964870 | 1973988325234862850 | 7342393475714082674 | envis, step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15 | G1 |
| `txn.WarnOfExpensiveRequest.implOk` | 943590947839611978 | 14345311493532604605 | 4498330899392268386 | step 2, step 3, step 4, step 6, step 7, step 11, step 15 | G2 |
| `txn.WarnOfFailedRequest.implOk` | 15403222125397983792 | 18220438525179569099 | 15038094839518985816 | step 2, step 3, step 4, step 6, step 7, step 11, step 15 | G2 |
| `txnRequestStringer.String.implOk` | 8640505353938545423 | 2984806940401129192 | 11680556202532575239 | step 3, step 4, step 6, step 7 | G2 |
| `v3rpc.logUnaryRequestStats.implOk` | 11016940735254600557 | 1686108404409696953 | 11896981791007343027 | step 2, step 3, step 4, step 5b, step 6, step 7, step 11, step 15, step 16 | G3 |

## Step 19: p2-su-etaxioms (`132b2b5d950`, tree `51207b4e9e6`)

Against step 18. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.


## Step 20: p2-su-httpproxy (`b50404c8a7f`, tree `06263ee5111`)

Against step 19. Request: `p2-su-httpproxy/request.md`.
- Collections that differ (11): etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, k8s-all-single-process, k8s-dist, k8s-robust, putget-dist, robust-scaffold, server, snapshot
- The axiom's own text changes in this step, as approved (it asks for more). It is byte-identical to the branch's.
- Values that differ from the request, by what moved the row before: 1 by step 2 (logger), step 3 (listenconfig), step 5b (timeoutconn), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1), step 18 (omit2). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (1 rows): changed none; new `EtcdGrove.EtcdPb.LeaseIntReqC`, `EtcdGrove.EtcdPb.LeaseIntReqC.ttlReq`, `EtcdGrove.EtcdPb.LeaseIntReqC.uf`, `EtcdGrove.EtcdPb.LeaseTTLReqC`, `EtcdGrove.EtcdPb.LeaseTTLReqC.id`, `EtcdGrove.EtcdPb.LeaseTTLReqC.keys`, `EtcdGrove.EtcdPb.LeaseTTLReqC.uf`, `EtcdGrove.EtcdPb.boolF`, `EtcdGrove.EtcdPb.leaseIntReqEnc`, `EtcdGrove.EtcdPb.leaseIntReqRecs`, `EtcdGrove.EtcdPb.leaseIntReqUfValid`, `EtcdGrove.EtcdPb.leaseInternalReqSchema`, `EtcdGrove.EtcdPb.leaseTTLReqEnc`, `EtcdGrove.EtcdPb.leaseTTLReqRecs` and 668 more; gone `EtcdGrove.rafthttp.addPeerToProber.implSpec`

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `rafthttp.addPeerToProber.implOk` | 12917788265850231547 | 5837049364380513692 | 15307083030191304039 | step 2, step 3, step 5b, step 6, step 7, step 11, step 15, step 18 | G1 |

## Step 21: p2-su-preface (`25064e273aa`, tree `c9b7d127e7a`)

Against step 20. Request: `p2-su-preface/request.md`, without envis's 11 (landed).
- Collections that differ (21): cache-client, client, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, k8s, k8s-all-single-process, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, putget-dist, quepaxa, recipes, robust-scaffold, slice, watch
- **In the request, not moved here**: `rafthttp.addPeerToProber.implOk`: step 20 moved it already, and this step adds nothing to it
- The branch's new axiom `grpcCliPI_first` is in the tree, with the branch's text, but no result reaches it: it is no row until something uses it.
- Values that differ from the request, by what moved the row before: 3 by step 3 (listenconfig), step 6 (cfg), step 7 (parseip), step 18 (omit2); 1 by step 2 (logger), step 3 (listenconfig), step 6 (cfg), step 7 (parseip), step 11 (batch), step 15 (http1), step 16 (maininit), step 18 (omit2). All are attributed.

Definitions that moved the rows (constants whose hash changed, those newly reached, those no longer reached):

- **G1** (2 rows): changed `EtcdGrove.grpcConnCore`; new `EtcdGrove.bytesSplit`, `EtcdGrove.bytesSplit._f`, `EtcdGrove.bytesSplit.match_1`, `EtcdGrove.bytesSplit.match_3`, `EtcdGrove.decNumeral?`, `EtcdGrove.grpcConnDirect`, `EtcdGrove.http.noProxyEnv`, `EtcdGrove.http.proxyEnvKeys`, `EtcdGrove.netAddrLit`, `EtcdGrove.netAddrLit._sparseCasesOn_1`, `EtcdGrove.netAddrLit._sparseCasesOn_2`, `EtcdGrove.netAddrLit.match_1`, `EtcdGrove.netAddrLit.match_5`, `EtcdGrove.targetEndpoint` and 315 more
- **G2** (1 rows): changed `EtcdGrove.dialOptFnOk`, `EtcdGrove.grpc.WithKeepaliveParams.spec`, `EtcdGrove.grpcDialOptIs`; new `EtcdGrove.dialOptFnOk._proof_1`; gone `EtcdGrove.grpcStateOk._proof_1`
- **G3** (1 rows): changed `EtcdGrove.storagefeature.defaultFeatureSupportChecker.CheckClient.implSpec`, `k8s_io.apiserver.pkg.storage.etcd3.checkClientOk`; new `EtcdGrove.GrpcDialOpt`, `EtcdGrove.GrpcDialOpt.casesOn`, `EtcdGrove.GrpcDialOpt.ctorIdx`, `EtcdGrove.GrpcDialOpt.defaultScheme`, `EtcdGrove.GrpcDialOpt.insecure`, `EtcdGrove.GrpcDialOpt.keepalive`, `EtcdGrove.GrpcDialOpt.localDNS`, `EtcdGrove.GrpcDialOpt.noProxy`, `EtcdGrove.GrpcDialOpt.perRPCCreds`, `EtcdGrove.GrpcDialOpt.rec`, `EtcdGrove.GrpcDialOpt.resolvers`, `EtcdGrove.GrpcDialOpt.streamInterceptor`, `EtcdGrove.GrpcDialOpt.transportCreds`, `EtcdGrove.GrpcDialOpt.unaryInterceptor` and 370 more

| Axiom | Before | After | In the request | Why the value differs from it | Group |
|---|---|---|---|---|---|
| `grpc.ClientConn.Invoke.wp_proof` | 14760369635122621824 | 3155953450252693313 | 1533496847616730400 | step 3, step 6, step 7, step 18 | G1 |
| `grpc.ClientConn.NewStream.wp_proof` | 11538766987355553263 | 12995313064321298310 | 10147639516582558891 | step 3, step 6, step 7, step 18 | G1 |
| `grpc.WithKeepaliveParams.wp_proof` | 5558165941938907499 | 6653280149997950156 | 13850051599464997161 | step 3, step 6, step 7, step 18 | G2 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 2683656942709428193 | 29640988257652878 | 13552619601883414013 | step 2, step 3, step 6, step 7, step 11, step 15, step 16, step 18 | G3 |
