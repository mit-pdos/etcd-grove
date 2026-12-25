# The trust rows of each landing step

Measured by building every step's tree on `lean` 41231e0787b with **the old Perennial pin** (the pin move, `PIN-EDITS.md`, was not in; it may change values). Branch `p2-su-landtrial2/2026-12-25`, never to land; no baseline was updated.
A step's rows are its tree's fingerprints against the previous step's, not against the recorded baseline. Step 0, `lean` itself, matches its baseline.

- **beyond**: names the step moves that its request does not list. **not moved**: names the request lists that do not move here. **other value**: listed, but with another value than shown.
- **text**: axioms whose own statement (the axiom and the spec definitions it names, comments left out) reads differently here than on the branch.
- A dash under "approves" means that the step changes nothing trusted. The state of the approvals is in `APPROVALS.md`.

| # | Branch | sha | Approves | Changed | New | Gone | Collections | Beyond | Not moved | Other value | Text |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | notes | `e81b185bca5` | nobody | 0 | 0 | 0 | 0 | none | 0 | 0 | no Lean file changes: not built |
| 2 | logger | `aa3be268c72` | Frans | 26 | 0 | 0 | 12 | none | none | 9 | none |
| 3 | listenconfig | `d9572caf7d9` | Frans | 71 | 0 | 0 | 29 | none | none | 24 | none |
| 4 | serve-fix | `c2e9bf156c6` | Frans, Upamanyu | 74 | 1 | 1 | 38 | none | none | 70 | none |
| 5 | errlog | `c684ef8aaf3` | E | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 6 | cfg | `efa57589314` | Frans | 81 | 0 | 0 | 36 | none | none | 70 | none |
| 7 | parseip | `e885e0340b4` | see request | 79 | 0 | 0 | 56 | none | none | 76 | none |
| 8 | mlaw | `516c6890b48` | - | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 9 | rest | `456f7c8ba3a` | - | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 10 | start | `bddbf7c9349` | - | 0 | 0 | 0 | 0 | none | none | 0 | none |
| 11 | batch | `8906fdaa4c0` | Upamanyu, Frans | | | | | | | | not measured yet |
| 12 | close | `0c441a18d8e` | - | | | | | | | | not measured yet |
| 13 | v3c | `db235f8a821` | - | | | | | | | | not measured yet |
| 14 | lisnone | `4fe3bbf0671` | E | | | | | | | | not measured yet |
| 15 | http1 | `02c88e8b62e` | E, Frans | | | | | | | | not measured yet |
| 16 | maininit | `5784bfa0eb5` | E, Frans | | | | | | | | not measured yet |
| 17 | omit | `99139f05600` | - | 0 | 0 | 0 | 0 | none | 0 | 0 | no Lean file changes: not built |
| 18 | omit2 | `51db411bbcd` | see request | | | | | | | | not measured yet |
| 19 | etaxioms | `132b2b5d950` | - | | | | | | | | not measured yet |
| 20 | httpproxy | `b50404c8a7f` | E | | | | | | | | not measured yet |
| 21 | preface | `25064e273aa` | E, Frans | | | | | | | | not measured yet |




## Step 2: p2-su-logger (`aa3be268c72`, tree `7049c6fd7c3`)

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

## Step 3: p2-su-listenconfig (`d9572caf7d9`, tree `7bdbfc53d69`)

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

## Step 4: p2-su-serve-fix (`c2e9bf156c6`, tree `0a92a881a8e`)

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

## Step 5: p2-su-errlog (`c684ef8aaf3`, tree `4fbb8bb753b`)

Against step 4. Request: `p2-su-errlog/request.md` (no rows).
No row moves, no collection differs.

## Step 6: p2-su-cfg (`efa57589314`, tree `66c2177a11b`)

Against step 5. Request: packet, parts 1 and 2.
- Collections that differ (36): apply, backend, bbolt-etcdapi, cache-client, client, compactor-pilot, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, httpdriver, k8s, k8s-all-single-process, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, mvccfull, putget-dist, quepaxa, rabia, raft-witness, recipes, robust-scaffold, server, slice, snapshot, swiftpaxos, txn, v3rpc, watch
- Not in the request because an earlier step introduces them: `http.ServerServe_implOk` (step 4)
- In the request, but an earlier step (or this one) removes them: `http.Serve_implOk` (step 4)
- The branch already contained the change of step(s) [2] (found by equal values).
- Values that differ from the request, by what moved the row before: 59 by step 3 (listenconfig), step 4 (serve-fix); 11 by envis (landed), step 3 (listenconfig), step 4 (serve-fix). All are attributed.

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
| `EtcdServer.leaseTimeToLive.implOk` | 12202331851135840131 | 71897678767150727 | 9457353645139066209 | envis, step 3, step 4 | G4 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 477827258070218671 | 3903436805264420931 | 7837461902029203333 | envis, step 3, step 4 | G4 |
| `EtcdServer.monitorClusterVersions.implOk` | 6869812428266950487 | 11488374794906426035 | 3826326041301102443 | envis, step 3, step 4 | G4 |
| `EtcdServer.monitorStorageVersion.implOk` | 9940720219275311201 | 18004939123350102785 | 15619919378228787467 | envis, step 3, step 4 | G4 |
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
| `bootstrap.wp_proofOne` | 16742783068537461443 | 6239657462960737523 | 5019114579710119073 | envis, step 3, step 4 | G4 |
| `bootstrap.wp_proofRestart` | 17087711615157353323 | 8845079595448190391 | 5331545370610687697 | envis, step 3, step 4 | G4 |
| `bootstrap.wp_proofUnserved` | 2349094412681109534 | 11606174562008907778 | 15254313394719289140 | envis, step 3, step 4 | G4 |
| `bootstrap.wp_proof_dist` | 8822496505875798843 | 11106212373111436959 | 15496612682612946481 | envis, step 3, step 4 | G4 |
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
| `rafthttp.addPeerToProber.implOk` | 11177488092214165544 | 17484924316185704226 | 16624236658503107315 | step 3, step 4 | G10 |
| `snap.NewMessage.implOk` | 12492996355867527622 | 6050669960707220166 | same value |  | G11 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 6257984541438088556 | 12593827822508480730 | same value |  | G10 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 12611580558993408424 | 13248615654261428020 | same value |  | G11 |
| `storage.NewBackendQuota.wp_proof` | 302072528315895624 | 9111773221637982896 | 14863595656471871457 | step 3, step 4 | G8 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 5445818813558525159 | 10998173890728129512 | 4472669595413656371 | step 3, step 4 | G7 |
| `streamKeyFromCtx.implOk` | 8430284505471241290 | 12345792553543402757 | 6427732553724484922 | step 3, step 4 | G7 |
| `transport.NewTimeoutTransport.implOk` | 9239007163915877563 | 856938710215405107 | 8988649470015607133 | envis, step 3, step 4 | G6 |
| `txn.WarnOfExpensiveRequest.implOk` | 14654132143789634329 | 12985894328147119109 | 9795086939087265666 | step 3, step 4 | G8 |
| `txn.WarnOfFailedRequest.implOk` | 18061140367755099419 | 5095760874827796419 | 6253867949997250408 | step 3, step 4 | G8 |
| `txnRequestStringer.String.implOk` | 10230383268197696287 | 1011768731864876123 | 17513331683379819028 | step 3, step 4 | G2 |
| `v3rpc.logUnaryRequestStats.implOk` | 12551564086107460805 | 1620876493900548417 | 10513631669591632800 | step 3, step 4 | G4 |
| `zap.Stack.implOk` | 2406831462474683193 | 2962310331837319401 | same value |  | G6 |

## Step 7: p2-su-parseip (`e885e0340b4`, tree `3336043e016`)

Against step 6. Request: packet, part 3.
- Opaque definitions: new none; gone `Perennial.net.netip.Addr.Is4.impl`, `Perennial.net.netip.ParseAddr.impl`
- Collections that differ (56): apply, backend, cache, cache-client, cacher, client, clientgo-cache, clientgo-informers, compactor-pilot, concurrency, craq, epaxos, etcd-all-single-process, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, gryff, hraft, hraft-antithesis, hraft-antithesis-nocrash, httpdriver, k8s, k8s-all-single-process, k8s-apimodel, k8s-authz, k8s-compactor, k8s-dist, k8s-robust, lease, lease-served, lease-timing, leasing, models-net, mvcc, mvcc-compaction, mvccfull, putget-dist, quepaxa, read, recipes, robust-scaffold, rpcdriver, server, server-raft, slice, snapshot, swiftpaxos, txn, v3rpc, wal-fsext, wal-safe, wal-tester, watch
- Not in the request because an earlier step introduces them: `http.ServerServe_implOk` (step 4)
- In the request, but an earlier step (or this one) removes them: `http.Serve_implOk` (step 4)
- Values that differ from the request, by what moved the row before: 46 by step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 9 by envis (landed), step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 13 by step 2 (logger), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 2 by step 6 (cfg); 2 by envis (landed), step 3 (listenconfig), step 4 (serve-fix), step 6 (cfg); 4 by step 2 (logger), step 6 (cfg). All are attributed.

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
| `EtcdServer.leaseTimeToLive.implOk` | 71897678767150727 | 6450322908407210779 | 16077723031170991602 | envis, step 2, step 3, step 4, step 6 | G1 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 3903436805264420931 | 15620183949959554543 | 17077504532682111246 | envis, step 2, step 3, step 4, step 6 | G1 |
| `EtcdServer.monitorClusterVersions.implOk` | 11488374794906426035 | 17740956980947473659 | 3508006356444633444 | envis, step 2, step 3, step 4, step 6 | G1 |
| `EtcdServer.monitorStorageVersion.implOk` | 18004939123350102785 | 13029457190529197641 | 1277458319465066472 | envis, step 2, step 3, step 4, step 6 | G1 |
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
| `bootstrap.wp_proofOne` | 6239657462960737523 | 9698028408614760175 | 1457098770403052590 | envis, step 2, step 3, step 4, step 6 | G1 |
| `bootstrap.wp_proofRestart` | 8845079595448190391 | 254923606668645255 | 2915558688875387274 | envis, step 2, step 3, step 4, step 6 | G1 |
| `bootstrap.wp_proofUnserved` | 11606174562008907778 | 14346230313578087338 | 2599179574030442951 | envis, step 2, step 3, step 4, step 6 | G1 |
| `bootstrap.wp_proof_dist` | 11106212373111436959 | 15676961571402499315 | 956438316089108106 | envis, step 2, step 3, step 4, step 6 | G1 |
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
| `rafthttp.addPeerToProber.implOk` | 17484924316185704226 | 3320251698532045190 | 8456806116546278086 | step 2, step 3, step 4, step 6 | G1 |
| `snap.NewMessage.implOk` | 6050669960707220166 | 5248038768526442998 | 10346254419675795133 | step 2, step 6 | G4 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 12593827822508480730 | 6447756838070185573 | 16478644192490012016 | step 2, step 6 | G5 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 13248615654261428020 | 16701375457283656188 | 14479187192667257339 | step 2, step 6 | G4 |
| `storage.NewBackendQuota.wp_proof` | 9111773221637982896 | 8789086826861000168 | 16144900591664362210 | step 2, step 3, step 4, step 6 | G1 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 10998173890728129512 | 10328662371824177274 | 50877023101937197 | step 2, step 3, step 4, step 6 | G2 |
| `streamKeyFromCtx.implOk` | 12345792553543402757 | 18351369159202192191 | 3634945831926353652 | step 2, step 3, step 4, step 6 | G2 |
| `transport.NewTimeoutTransport.implOk` | 856938710215405107 | 11720103438312403579 | 10802138203401624622 | envis, step 2, step 3, step 4, step 6 | G1 |
| `txn.WarnOfExpensiveRequest.implOk` | 12985894328147119109 | 13732806611694233513 | 5904116697800232573 | step 2, step 3, step 4, step 6 | G1 |
| `txn.WarnOfFailedRequest.implOk` | 5095760874827796419 | 5793752829739103031 | 13515798541500889947 | step 2, step 3, step 4, step 6 | G1 |
| `txnRequestStringer.String.implOk` | 1011768731864876123 | 8640505353938545423 | 11524465485098403576 | step 3, step 4, step 6 | G1 |
| `v3rpc.logUnaryRequestStats.implOk` | 1620876493900548417 | 5104766104017004961 | 9936019461428210703 | step 2, step 3, step 4, step 6 | G1 |
| `zap.Stack.implOk` | 2962310331837319401 | 16486001982727563650 | 15194480687240530213 | step 2, step 6 | G5 |

## Step 8: p2-su-mlaw (`516c6890b48`, tree `bfb787fdd1a`)

Against step 7. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.

## Step 9: p2-su-rest (`456f7c8ba3a`, tree `a92e3e52fbf`)

Against step 8. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.

## Step 10: p2-su-start (`bddbf7c9349`, tree `4363f1f081b`)

Against step 9. Request: none: the branch changes nothing trusted.
No row moves, no collection differs.
