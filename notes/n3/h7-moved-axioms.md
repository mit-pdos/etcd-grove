# hNS H7: axioms whose fingerprints move (running list)

For the land request (coordinator-E #84 7507725931, "Sequencing"): every axiom whose deep fingerprint H7 moves,
with the reason and the approval. Whoever lands second (H7 or lease-timing's `lease-s5b`) lists the moved hashes
against `lean` at that time; coordinator-E checks the set equals the union of what was reviewed. Fingerprints are
`etc/tcb-baseline.txt`'s (before) and the H7 branch's `etc/tcb-report.py --check` (after); "pending" = not yet built.

| Axiom | Before | After | Reason | Approval |
|---|---|---|---|---|
| `bootstrap.wp_proofOne` | 10784110933042678611 | 16622670992682038933 | T3 (`bootOkK`/`dataHalfK`) | #90 7504984964 |
| `bootstrap.wp_proof_dist` | 3555044729874584963 | 13915039719521139865 | T3 | #90 7504984964 |
| `bootstrap.wp_proofUnserved` | 11416474617985732576 | 12909296776862915334 | T3 | #90 7504984964 |
| `bootstrap.wp_proofOne`, `wp_proofRestart` (10179259843022269713), `wp_proofUnserved`, `wp_proof_dist`; `etcd_dist.Serve_dist.wp_proof` (18092375743758645478) | (as above / listed) | `wp_proofOne` 11244525524152036055, `wp_proofRestart` 7560608808477970475, `wp_proofUnserved` 15861926168868669188, `wp_proof_dist` 6390995092242554323, `Serve_dist.wp_proof` 15564509578137572028 (built on `nomode-n3-h7-n1`, with T3; nothing else moved) | Gap 1: `WalAbsD.nameZero` | #84 7507725931 item 1; `axiom` review passed #84 7507805415 |
| 35 axioms (list: ledger "hNS H7 N1-b") | listed there | sub-table below | N1-b: `PhOkS` `.reading` gains `∀ b, u b → s b` | #84 7507725931 item 2; `axiom` review passed #84 7507805415 |
| `http.NewRequest_ok` | 4353193181945161566 | 8494133907997385840 | `http.urlHostOk` opaque → definition | #84 7507725931 C |
| `http.ClientGet_ok` | 13601320828094871223 | 10628138849691052093 | the same | #84 7507725931 C |
| `types.NewURLs.wp_proof` | 7871495194403947367 | 12086854144772096467 | the same | #84 7507725931 C |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 3599459752192904282 | 14027464976856456130 | the same | #84 7507725931 C |
| `etcd_dist.Serve_dist.wp_proof` | 18092375743758645478 | 8677096451112217192 | the same (and Gap 1, above) | #84 7507725931 C; Gap 1 #84 7507805415 |
| `bootstrap.wp_proof_dist` | 3555044729874584963 | 3016819842623947871 | T3, Gap 1, and the `types.plainHostPort := http.urlHostOk` redefinition (it reaches `types.plainPeerURL`; the accepted strings are unchanged, `types.plainHostPort_former`) | T3 #90 7504984964; Gap 1 #84 7507805415; redefinition #84 7508272217 |

**Combined measurement** (n5, 2026-12-08, `nomode-n3-h7-n5` with `nomode-n3-h7` 87d23fcbe3 merged: T3, Gap 1 and the
urlHostOk change together; `TCB_CACHE= etc/tcb-report.py --check` on the VM): exactly these nine CHANGED, baseline → branch:
`bootstrap.wp_proofOne` 10784110933042678611 → 11244525524152036055, `bootstrap.wp_proofRestart` 10179259843022269713 →
7560608808477970475, `bootstrap.wp_proofUnserved` 11416474617985732576 → 15861926168868669188, `bootstrap.wp_proof_dist`
3555044729874584963 → 3016819842623947871, `etcd_dist.Serve_dist.wp_proof` 18092375743758645478 → 8677096451112217192,
`etcd_dist.NewPeerHandler_dist.wp_proof` 3599459752192904282 → 14027464976856456130, `http.ClientGet_ok`
13601320828094871223 → 10628138849691052093, `http.NewRequest_ok` 4353193181945161566 → 8494133907997385840,
`types.NewURLs.wp_proof` 7871495194403947367 → 12086854144772096467; and "gone: opaque http.urlHostOk". Nothing else.

The opaque `http.urlHostOk` leaves `etc/tcb-baseline.txt` (`etc/tcb-report.py --check --update` at landing, against `lean`
then; named in the land request).

### N1-b: the 35 (branch `nomode-n3-h7-n2os/2026-12-08`, built on H7 `9c02abadde` with T3)

"Before" is `etc/tcb-baseline.txt`'s, "after" the branch's `TCB_CACHE= etc/tcb-report.py --check` on the VM
(2026-12-08): exactly these 35 move, nothing else (T3's three are among them, their "after" here is T3 and N1-b
together). Approval: #84 7507725931 item 2, `axiom` review passed #84 7507805415.

| Axiom | Before | After |
|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | 8860908498766295094 | 4549156594496558573 |
| `EtcdServer.monitorStorageVersion.wp_proof` | 4954455174459022860 | 3572328165684420919 |
| `EtcdServer.rangeStream.wp_proof` | 11562843668026771205 | 6132328443068475026 |
| `auth.NewAuthStore.wp_proof` | 13838527782884531335 | 11923778183304710320 |
| `backend.newBoltLoggerZap.wp_proof` | 3605338957475861148 | 3618102420440249651 |
| `bootstrap.wp_proofOne` | 10784110933042678611 | 1397363179633532250 |
| `bootstrap.wp_proofRestart` | 10179259843022269713 | 3155602464689231266 |
| `bootstrap.wp_proofUnserved` | 11416474617985732576 | 4759572149940420561 |
| `bootstrap.wp_proof_dist` | 3555044729874584963 | 1229245236089852798 |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 3599459752192904282 | 6249817993831338537 |
| `etcd_dist.RequestProgress_dist.wp_proof` | 5485240864237538849 | 6235268482381696214 |
| `etcd_dist.Serve_dist.wp_proof` | 18092375743758645478 | 2324557961235193269 |
| `etcd_dist.Watch_dist.wp_proof` | 7985778914063949099 | 7882552803488336384 |
| `etcd_dist.authd.Auth_AuthEnable_dist.wp_proof` | 13195432881289882621 | 6257811014127224526 |
| `etcd_dist.authd.Auth_RoleAdd_dist.wp_proof` | 16293645652731074012 | 1944213651825451063 |
| `etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof` | 15441616093800937923 | 7481654612617093208 |
| `etcd_dist.authd.Auth_UserAdd_dist.wp_proof` | 13840932919427605126 | 14513668204414650337 |
| `etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof` | 2125680496824200749 | 4792135136925360610 |
| `etcd_dist.authd.KV_DeleteOn_dist.wp_proof` | 2127262822870825345 | 585727298828359402 |
| `etcd_dist.authd.KV_GetOn_dist.wp_proof` | 5395630621085818625 | 16668422387608709198 |
| `etcd_dist.authd.KV_PutOn_dist.wp_proof` | 4901984025646055796 | 13386230195765619599 |
| `etcd_dist.authd.Lease_GrantOn_dist.wp_proof` | 4293936845180791323 | 16157143921827343312 |
| `etcd_dist.authd.Lease_LeasesOn_dist.wp_proof` | 12229285931491436797 | 13504420805123817902 |
| `etcd_dist.authd.Lease_RevokeOn_dist.wp_proof` | 14770717763645046686 | 15552025893568187321 |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | 3115537284921700891 | 9565659087474286752 |
| `etcd_dist.authd.New_user_dist.wp_proof` | 5111159110464150399 | 5173851310463804000 |
| `etcd_dist.authd.Txn_CommitOn_dist.wp_proof` | 2141770358270483016 | 15927656009104209479 |
| `etcd_dist.authd.WatchOn_dist.wp_proof` | 1188625192394657575 | 10739064419642405032 |
| `http.ClientGet_ok` | 13601320828094871223 | 13587729487405887064 |
| `http.CloseIdleConnections_ok` | 13956132895075533897 | 13087651509077833274 |
| `leasehttp.ClientDo.wp_proof` | 13387259773877863089 | 5179858244876512042 |
| `snap.Snapshotter.DBFilePath.wp_proof` | 2741064716733378348 | 11956444886159615555 |
| `snap.Snapshotter.ReleaseSnapDBs.wp_proof` | 4407692516470843014 | 43193024272999981 |
| `snap.Snapshotter.SaveDBFrom.wp_proof` | 10898940954875257931 | 8614128688119559688 |
| `transport.NewTimeoutTransport.wp_proof` | 15643159601675183211 | 14892602460902598400 |

Not moved (checked): N3, N8, N6, N5 step 1 (option (A)), N1 (c), N1-e, N1-d, `Unsaved`'s `DirFits` premise, N1-c (`readWALNames.spec`), N1 option 1 (`wal.Unsaved.spec`: on top of H7 `e28dc509b4` the 30 N1-b axioms outside Gap 1 have N1-b's values exactly, and nothing outside the 35 moves; Gap 1's five with Gap 1, N1-b and T3 together: `wp_proofOne` 15449148500963309592, `wp_proofRestart` 5600185912031152808, `wp_proofUnserved` 58027111581161715, `wp_proof_dist` 10038642075184550756, `Serve_dist` 2356885247843454527).


## Combined measurement, H7 head 42c59f6fb8 (T3, Gap 1, N1-b, urlHostOk; 2026-12-08)

`TCB_CACHE= etc/tcb-report.py --check` on the VM after a full build: exactly these 37 CHANGED (baseline → branch), all in the
lists above, and "gone from the trust base: opaque http.urlHostOk". Nothing else. (Landing re-measures against `lean` then.)

| Axiom | Baseline | Branch |
|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | 8860908498766295094 | 4549156594496558573 |
| `EtcdServer.monitorStorageVersion.wp_proof` | 4954455174459022860 | 3572328165684420919 |
| `EtcdServer.rangeStream.wp_proof` | 11562843668026771205 | 6132328443068475026 |
| `auth.NewAuthStore.wp_proof` | 13838527782884531335 | 11923778183304710320 |
| `backend.newBoltLoggerZap.wp_proof` | 3605338957475861148 | 3618102420440249651 |
| `bootstrap.wp_proofOne` | 10784110933042678611 | 15449148500963309592 |
| `bootstrap.wp_proofRestart` | 10179259843022269713 | 5600185912031152808 |
| `bootstrap.wp_proofUnserved` | 11416474617985732576 | 58027111581161715 |
| `bootstrap.wp_proof_dist` | 3555044729874584963 | 8668094246329805328 |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 3599459752192904282 | 12978476575376320761 |
| `etcd_dist.RequestProgress_dist.wp_proof` | 5485240864237538849 | 6235268482381696214 |
| `etcd_dist.Serve_dist.wp_proof` | 18092375743758645478 | 616417615105925843 |
| `etcd_dist.Watch_dist.wp_proof` | 7985778914063949099 | 7882552803488336384 |
| `etcd_dist.authd.Auth_AuthEnable_dist.wp_proof` | 13195432881289882621 | 6257811014127224526 |
| `etcd_dist.authd.Auth_RoleAdd_dist.wp_proof` | 16293645652731074012 | 1944213651825451063 |
| `etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof` | 15441616093800937923 | 7481654612617093208 |
| `etcd_dist.authd.Auth_UserAdd_dist.wp_proof` | 13840932919427605126 | 14513668204414650337 |
| `etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof` | 2125680496824200749 | 4792135136925360610 |
| `etcd_dist.authd.KV_DeleteOn_dist.wp_proof` | 2127262822870825345 | 585727298828359402 |
| `etcd_dist.authd.KV_GetOn_dist.wp_proof` | 5395630621085818625 | 16668422387608709198 |
| `etcd_dist.authd.KV_PutOn_dist.wp_proof` | 4901984025646055796 | 13386230195765619599 |
| `etcd_dist.authd.Lease_GrantOn_dist.wp_proof` | 4293936845180791323 | 16157143921827343312 |
| `etcd_dist.authd.Lease_LeasesOn_dist.wp_proof` | 12229285931491436797 | 13504420805123817902 |
| `etcd_dist.authd.Lease_RevokeOn_dist.wp_proof` | 14770717763645046686 | 15552025893568187321 |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | 3115537284921700891 | 9565659087474286752 |
| `etcd_dist.authd.New_user_dist.wp_proof` | 5111159110464150399 | 5173851310463804000 |
| `etcd_dist.authd.Txn_CommitOn_dist.wp_proof` | 2141770358270483016 | 15927656009104209479 |
| `etcd_dist.authd.WatchOn_dist.wp_proof` | 1188625192394657575 | 10739064419642405032 |
| `http.ClientGet_ok` | 13601320828094871223 | 1228539363307622382 |
| `http.CloseIdleConnections_ok` | 13956132895075533897 | 13087651509077833274 |
| `http.NewRequest_ok` | 4353193181945161566 | 8494133907997385840 |
| `leasehttp.ClientDo.wp_proof` | 13387259773877863089 | 5179858244876512042 |
| `snap.Snapshotter.DBFilePath.wp_proof` | 2741064716733378348 | 11956444886159615555 |
| `snap.Snapshotter.ReleaseSnapDBs.wp_proof` | 4407692516470843014 | 43193024272999981 |
| `snap.Snapshotter.SaveDBFrom.wp_proof` | 10898940954875257931 | 8614128688119559688 |
| `transport.NewTimeoutTransport.wp_proof` | 15643159601675183211 | 14892602460902598400 |
| `types.NewURLs.wp_proof` | 7871495194403947367 | 12086854144772096467 |

**N4/T4 and N2 B2 (n4b, 2026-12-08).** No fingerprint moved by N4/T4 or N2 B2: at `nomode-n3-h7-n4b` c4056f070e (H7
f661ac4a7b-era head with F2/N7, n4's (c2) b18bb0cbff and n2os 88fa0cbfc4 merged), `TCB_CACHE= etc/tcb-report.py --check`
after a full VM build gives exactly the 37 CHANGED of the combined table above, every "after" value identical. No axiom
mentions `SrvKN`, `srvKeyF`, `srvKeepAt`, `dataKeepF`, `dataDbRow`, `DataSub`, `dataSubClaims`, `dbOpenF`,
`srvOpenLeftLaw`, `bkRecTok`, `DirCl` or `srvMemberDir` (a scratch `nomention` collection over all 10316 roots), and no
`TopLevelRobustness` statement names them (or `bootstrapContractK`, `dbLeftK`, `NewServer.spec`); theorem A's statement
changes through `hNSF` as ledger "hNS H7 (d) + F1" records.

## Re-measured against lean 3383ddb99a (cluster-writers), H7 head 14990673fc (2026-12-09)

Full VM build, then `TCB_CACHE= etc/tcb-report.py --check`. Exactly these 37 CHANGED (lean's `etc/tcb-baseline.txt` → H7), plus "gone from the trust base: opaque http.urlHostOk". Nothing else. n4b measured the same 37 rows independently at 14990673fc and again after S1 (320a998a96): identical. `--check --update` changes exactly these 37 rows of `etc/tcb-baseline.txt` plus the opaque's removal (75 lines: log `logs/h7/lead/baseline-update-14990673.diff`). Column "base": `=` the lean value equals the 42c59f6fb8 table's baseline; `cw` cluster-writers (lean 5ab5428967's recorded moves) moved lean's value.

| Axiom | lean | H7 | base | Why H7 moves it |
|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | 10052151698719699551 | 17538115893609271924 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `EtcdServer.monitorStorageVersion.wp_proof` | 11285337626323308797 | 10778233268994330726 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `EtcdServer.rangeStream.wp_proof` | 3741385665918807476 | 13982020078622639675 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `auth.NewAuthStore.wp_proof` | 13838527782884531335 | 11923778183304710320 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `backend.newBoltLoggerZap.wp_proof` | 3605338957475861148 | 3618102420440249651 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `bootstrap.wp_proofOne` | 13956572819860004113 | 3620156908281634738 | cw | T3 (`bootOkK`/`dataHalfK`), Gap 1 (`WalAbsD.nameZero`), N1-b |
| `bootstrap.wp_proofRestart` | 16006809400097428971 | 4907939332608799678 | cw | T3 (`bootOkK`/`dataHalfK`), Gap 1 (`WalAbsD.nameZero`), N1-b |
| `bootstrap.wp_proofUnserved` | 18145899193998389358 | 8860011488085045629 | cw | T3 (`bootOkK`/`dataHalfK`), Gap 1 (`WalAbsD.nameZero`), N1-b |
| `bootstrap.wp_proof_dist` | 11951035575731011090 | 5529443738525021954 | cw | T3, Gap 1, N1-b, the urlHostOk redefinition, and (n) `specDist`'s `bootNetOk` premise (#84 7541221981) |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | 4194782300965991779 | 14182982630196137160 | cw | N1-b, urlHostOk |
| `etcd_dist.RequestProgress_dist.wp_proof` | 15288659726566802593 | 10334103701111872302 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.Serve_dist.wp_proof` | 4301911571321817031 | 2824321065600241834 | cw | Gap 1, N1-b, urlHostOk |
| `etcd_dist.Watch_dist.wp_proof` | 16205152857844989111 | 8376021521970383724 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Auth_AuthEnable_dist.wp_proof` | 6975220261277573137 | 17728735580568025442 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Auth_RoleAdd_dist.wp_proof` | 4160975107300551456 | 12200988788638007603 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof` | 5655248151009980283 | 5986498142653739136 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Auth_UserAdd_dist.wp_proof` | 13078779214833229338 | 15915801482379865997 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof` | 3296596132111409053 | 6973869506458601010 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.KV_DeleteOn_dist.wp_proof` | 15245434022009716733 | 17766350262344316846 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.KV_GetOn_dist.wp_proof` | 10517595372338827121 | 15435281946213815878 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.KV_PutOn_dist.wp_proof` | 11490396100833986176 | 16167418793121717763 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Lease_GrantOn_dist.wp_proof` | 3423272498135093251 | 17337004635511973832 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Lease_LeasesOn_dist.wp_proof` | 3916500673727070345 | 2945945795292351898 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Lease_RevokeOn_dist.wp_proof` | 15044751806937264122 | 13277658457810126781 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | 5808741967955368259 | 14454377088240720848 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.New_user_dist.wp_proof` | 14412430443941085715 | 3267830821552983948 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.Txn_CommitOn_dist.wp_proof` | 15513883427712788144 | 15859449076289769447 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `etcd_dist.authd.WatchOn_dist.wp_proof` | 6933466433919636703 | 89510920607932336 | cw | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `http.ClientGet_ok` | 13601320828094871223 | 1228539363307622382 | = | N1-b, urlHostOk |
| `http.CloseIdleConnections_ok` | 13956132895075533897 | 13087651509077833274 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `http.NewRequest_ok` | 4353193181945161566 | 8494133907997385840 | = | urlHostOk opaque → definition |
| `leasehttp.ClientDo.wp_proof` | 13387259773877863089 | 5179858244876512042 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `snap.Snapshotter.DBFilePath.wp_proof` | 2741064716733378348 | 11956444886159615555 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `snap.Snapshotter.ReleaseSnapDBs.wp_proof` | 4407692516470843014 | 43193024272999981 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `snap.Snapshotter.SaveDBFrom.wp_proof` | 10898940954875257931 | 8614128688119559688 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `transport.NewTimeoutTransport.wp_proof` | 15643159601675183211 | 14892602460902598400 | = | N1-b (`PhOkS` `.reading` gains `∀ b, u b → s b`) |
| `types.NewURLs.wp_proof` | 7871495194403947367 | 12086854144772096467 | = | urlHostOk opaque → definition |
