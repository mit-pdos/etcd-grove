# Trust-base rows of the logging branch over lean 83ed618cb90 (2026-12-23)

From a full build of e7fa6e47eb0. `etc/tcb-baseline.txt` and the collections are not updated: they wait for coordinator-E's OK on these
rows.

Trusted opaques (names only, no fingerprint):
- NEW `Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.String.impl` and `Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest.String.impl`:
  the bodies the two NEW axioms below are about;
- GONE `Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats.impl`.

"Before" is the value of the previous count (branch head b0561ee3ae5, over lean d1bbcbcbb4b). The 39 names and their kinds are the same as
then. "Why" says what moved the value since; each cause is a change already on lean, none is this branch's (its own diff to lean is the
same as before, except for the gRPC proxy's proofs, which no row reaches):
- a: `RequestOp.TypeAssumptions` has the new translated method `RequestOp.GetRequestDeleteRange`;
- b: `client/v3`'s `Assumptions` has the new `WithCompactPhysical`;
- c: the axiom takes the reflection and clock extensions as instances;
- d: `grpcRunCtx` has `metadata.outgoingCtxOkC` (approved in #102, 8008083320);
- e: `Serve`'s spec asks for grpc's package initialization.

| Kind | Axiom | lean's baseline | This branch | Before | Why |
|---|---|---|---|---|---|
| CHANGED | `AlarmMember.String.implOk` | 12836687143173546346 | 5446454193091733106 | 17699496370569217673 | a |
| NEW | `DeleteRangeRequest.String.implOk` | - | 10616010643380420500 | 9333747302703640147 | a |
| CHANGED | `EtcdServer.leaseTimeToLive.implOk` | 4791676615496218611 | 1858104474643081444 | 15394941398679638178 | a, b |
| CHANGED | `EtcdServer.leaseTimeToLive.implOk_peerProto` | 4273045715883629215 | 9623128882646825716 | 11534068161522645910 | a, b |
| CHANGED | `EtcdServer.monitorClusterVersions.implOk` | 14906754252814914057 | 3621076676358977630 | 3002900248326965008 | a, b |
| CHANGED | `EtcdServer.monitorStorageVersion.implOk` | 5075399906912691379 | 3855683214948438160 | 7219405360319037730 | a, b |
| CHANGED | `RangeRequest.String.implOk` | 2468578970409628083 | 10702634397717377259 | 6317495017315268832 | a |
| CHANGED | `auth.authStore.AuthInfoFromTLS.implOk` | 13299786389083308548 | 13291894096955845740 | 14779727157158238055 | a |
| CHANGED | `auth.newTokenProviderJWT.implOk` | 13089930344843359698 | 6412436161887765966 | 6690083582525529281 | a |
| CHANGED | `auth.redactToken.implOk` | 13953799763608321140 | 6525681322646051064 | 15174851525504470943 | a |
| CHANGED | `auth.tokenSimple.genTokenPrefix.implOk` | 5136025868003666351 | 1357516686713307047 | same |  |
| CHANGED | `bootstrap.wp_proofOne` | 5671775610244943844 | 11383259981892977503 | 16989805179119353370 | a, b, c |
| CHANGED | `bootstrap.wp_proofRestart` | 7598858100689559336 | 17373690153938374831 | 7311961585080564026 | a, b, c |
| CHANGED | `bootstrap.wp_proofUnserved` | 1927782967819580581 | 978722137617696822 | 5773619964290152404 | a, b, c |
| CHANGED | `bootstrap.wp_proof_dist` | 4832485214452022973 | 2131729534028383822 | 7997882646226948681 | a, b, c |
| CHANGED | `context.WithCancelValCtx.wp_core` | 8547304752827444716 | 16270067341686820170 | same |  |
| CHANGED | `grpc.ClientConn.Invoke.wp_proof` | 15581144367044957870 | 1366644430999975568 | 2602445773978145211 | c |
| CHANGED | `grpc.ClientConn.NewStream.wp_proof` | 1885823215947029721 | 7925729662802885495 | 4631752308247712554 | c |
| CHANGED | `grpc.Server.Serve.wp_proof` | 10179666842877005059 | 6246782088916605829 | 13101525729525342860 | c, d, e |
| CHANGED | `grpc.WithKeepaliveParams.wp_proof` | 11562920695385510441 | 6922510424930446867 | same |  |
| CHANGED | `grpc_prometheus.NewServerMetrics.implOk` | 3990489214078996658 | 8360656104859878784 | same |  |
| CHANGED | `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 1467902179887152039 | 17206332462557732713 | 2202476049114275414 | d |
| CHANGED | `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 13040464571455499733 | 9693220964558785495 | 5264901156266856208 | d |
| CHANGED | `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 8027713035733814031 | 11483346473317339061 | 10471558670721042494 | d |
| NEW | `loggablePutRequest.String.implOk` | - | 8121086423597894432 | 3918016305908446319 | a |
| CHANGED | `pbTxnRequestT_reg` | 9204391492580519837 | 5582317313929001120 | 16572184693269091870 | a, b |
| CHANGED | `raxos.msg.pbDecideRequestT_reqReg` | 10396572647631647340 | 12191436301280488294 | same |  |
| CHANGED | `raxos.msg.pbDecideResponseT_repReg` | 6015952219494414190 | 18361655617531408796 | same |  |
| CHANGED | `raxos.msg.pbDecisionsT_reqReg` | 12184979442073994877 | 16534563188191266067 | same |  |
| CHANGED | `raxos.msg.pbEmptyT_repReg` | 8297811053911435627 | 8415536582889494949 | same |  |
| CHANGED | `raxos.msg.pbProposerMessageT_reqReg` | 14696219388771751210 | 10650580216279517800 | same |  |
| CHANGED | `raxos.msg.pbRecorderResponseT_repReg` | 16984942819215163258 | 3561396351645644664 | same |  |
| CHANGED | `storage.NewBackendQuota.wp_proof` | 10460543598940962679 | 11617019688479955716 | 1885154053583716262 | a, b |
| CHANGED | `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 2000232889904456025 | 12917745299414446292 | 2454616546295237742 | a, b |
| CHANGED | `streamKeyFromCtx.implOk` | 9211601564931530153 | 18173476825816554836 | 3315619530111663438 | a, b |
| CHANGED | `txn.WarnOfExpensiveRequest.implOk` | 2904126022425441829 | 17837903791927741994 | 2289362889015997604 | a, b |
| CHANGED | `txn.WarnOfFailedRequest.implOk` | 14276411749772621975 | 17969029475238259372 | 562323717884363110 | a, b |
| CHANGED | `txnRequestStringer.String.implOk` | 6414359701647490842 | 9947204057663315656 | 6787114501030933379 | a |
| GONE | `v3rpc.logUnaryRequestStats.implOk` | 1376510194232423445 | - | same |  |
