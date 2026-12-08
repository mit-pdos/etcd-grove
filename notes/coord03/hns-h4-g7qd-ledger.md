# hNS H4 (4b): G7 (A) + Q-D, ledger entry text (etcd-grove-03, against nomode-n3-h4 @ fb521565ba; read-only, unbuilt)

```
## 2026-12-08: hNS H4 (4b): the first start's key and `.first false` row pin raft's arm `x` (G7, option (A)); the row holds `walNoSaveF`'s opened arm at `e ∧ blank` (Q-D: `walNoSaveF0`/`walNoSaveF1`)

- **Spec.** `srvKeyF`, `walNoSaveF` (split into new `walNoSaveF0`/`walNoSaveF1`, new row form `walNoSaveR`) and
  `srvKeepAt`'s `.first false` row (`Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvKeep.lean`); `srvMemberDir (gen, fresh)`
  (`MemberDir.lean`, read by `NewServer.specCase`, theorem A's open law `hNSF`); `srvKPayEq` (`FirstContractK.lean`, read
  by `bootstrapContractK`, theorem A's open law `hBK`); dist's `srvKeepFirst_alloc`, `wal_bootResLeftD_splitK`
  (`dist/crash/MemberSlotAlloc.lean`) and `memberKrOk_keyF` (`MemberKeepSlot.lean`). SpecPlan: nothing (no keep slot).
- **Defect.** (G7) The flip `srvKeepFirst_lendN` can't name raft's arm. `nodeVacantA_crashTok_agree` needs the vacancy,
  which `StartNode` has used up (`nodeVacantA … x` in, `nodeArm n γ x` out) before the flip runs. The row keeps only
  `∃ x', nodeCrashTok γ.cl id x'`, so reopening it gives a fresh `x''`. Yet `srvDurKeep k.γ id νk h` asks for
  `nodeCrashTok … νk.x`, and the installer asks for `nodeArm n γ γw.walK.x` (`rnBootOwn`: `γw.walK.x = l.x`). So
  `x'' = x` is needed and nothing gives it. (Q-D) At `e ∧ blank` the row's `walNoSaveF h blank` is still a disjunction.
  The first arm, with `blank = true`, is consistent with `γc` shot, so the flip can't take out `walHistH h [] true` for
  `rnFreshLendK`.
- **Evidence.** n3 #84 7498089372 (G7, options (A)/(B)); coordinator-E #84 7498109988 (option (A)); Q-D: etcd-grove-03 #84
  7471796484 (the key pins the WAL area, so `srvKN_eq_of_openKey` can use `walH_eq_of_key`; the area conjunct is done
  in 4a; at `e ∧ blank` the row holds the opened arm, matching the restart side, where the `γhw` one-shot pins the
  handle by `walHKey`). The row's `γc` tie (`blank = true` at `e` only with `γc` shot, i.e. after `wal.Create`) makes
  the opened arm the only possible one at `e ∧ blank`.
- **Change (before → after).**
  (1) `srvKeyF` gains `x` last, so the area stays at `hk.2.2.2.2.1`:
  `def srvKeyF (ρ : ReqNames) (γ : SrvRaft) (γc γi : GName) (a : WalA GF) (sd : w64 → IProp GF) : SrvKeepKey GF :=
     fun _ k => k.ρo = ρ ∧ k.γ = γ ∧ k.γc = γc ∧ k.γi = γi ∧ k.h.toWalA = a ∧ k.νk.sd = sd`
  → `def srvKeyF (ρ : ReqNames) (γ : SrvRaft) (γc γi : GName) (a : WalA GF) (sd : w64 → IProp GF) (x : CrashNames) :
     SrvKeepKey GF := fun _ k => k.ρo = ρ ∧ k.γ = γ ∧ k.γc = γc ∧ k.γi = γi ∧ k.h.toWalA = a ∧ k.νk.sd = sd ∧ k.νk.x = x`
  (2) `.first false` row, the token (in the same form as the area conjunct):
  `raftState γ.cl id RaftState.init ∗ (∃ x, nodeCrashTok γ.cl id x) ∗`
  → `raftState γ.cl id RaftState.init ∗
       (∃ x, nodeCrashTok γ.cl id x ∗ ⌜∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k → k.νk.x = x⌝) ∗`
  (`.restart false o`'s `(∃ x, nodeCrashTok γ.cl id x)` stays as it is.)
  (3) `srvMemberDir`, case `.gen …, .fresh ctxs`:
  `iprop(∃ (γd γc γi : GName) (a : WalA GF) (sd : w64 → IProp GF), ⌜kr = srvKeyF ρ γ γc γi a sd ∧ γ.snapLoc id = some γd⌝ ∗`
  `… ∗ (∃ x, nodeVacantA γ.cl id x) ∗`
  → `iprop(∃ (γd γc γi : GName) (a : WalA GF) (sd : w64 → IProp GF) (x : CrashNames),
       ⌜kr = srvKeyF ρ γ γc γi a sd x ∧ γ.snapLoc id = some γd⌝ ∗`  `… ∗ nodeVacantA γ.cl id x ∗`
  (4) `srvKPayEq`: `… ∧ k.νk.sd = kp.νk.sd ∧ …` → `… ∧ k.νk.sd = kp.νk.sd ∧ k.νk.x = kp.νk.x ∧ …`. Without it,
  `bootstrapContractK`'s pre `∀ k, srvKPayEq k kp → ∀ ph, kr ph k` fails at `kr = srvKeyF … x`. The caller takes
  `kp.νk.x := x`. This stays consistent at the `n` flip: `rnFreshLendK` gives `νk.x = x` (`l.x := x`).
  (5) `srvKeepFirst_alloc`: `(kr : WalA GF → SrvKeepKey GF) (hkr : ∀ a ph k, kr a ph k → k.h.toWalA = a)`, post
  `wal.bootResLeftK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗ ∃ (γph γt : GName) (a : WalA GF), srvKeepInv … (kr a) γph γt
  hG.goose_localGS ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗ token γt`
  → `(kr : WalA GF → CrashNames → SrvKeepKey GF) (hkr : ∀ a x ph k, kr a x ph k → k.h.toWalA = a ∧ k.νk.x = x)`, post
  `wal.bootResLeftK cfg ∗ ∃ (x : CrashNames) (γph γt : GName) (a : WalA GF), nodeVacantA γ.cl id x ∗ srvKeepInv …
  (kr a x) γph γt hG.goose_localGS ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗ token γt`.
  `memberKrOk_keyF` gains `(x : CrashNames)` after `sd`; its statement becomes `srvKeyF ρ γ γc γi a sd x` and its body
  is unchanged.
  (6) Q-D. `walNoSaveF`'s two arms become definitions, each with exactly the old arm's text:
  `def walNoSaveF0 (h : WalH GF) (blank : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
     iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := h.W) h.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
       (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗ (⌜o = none ∧ blank = false⌝ ∨
       (⌜o.isSome ∧ blank = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i) ∨ ⌜blank = false⌝))`
  `def walNoSaveF1 (h : WalH GF) (blank : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
     iprop(walHistH h [] true ∗ WalFs.walCleanI (W := h.W) h.dir h.γ.inc ∗
       ⌜blank = true ∧ ∃ id cid : w64, h.md = walMetaEnc id cid⌝)`
  `def walNoSaveF (h : WalH GF) (blank : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
     iprop(WalFs.dirDurable (W := h.W) h.r ∗ (walNoSaveF0 h blank ∨ walNoSaveF1 h blank))`
  (the meaning is unchanged; the crash side keeps reading it), and a new row form:
  `def walNoSaveR (h : WalH GF) (blank e : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
     iprop(WalFs.dirDurable (W := h.W) h.r ∗ if e && blank then walNoSaveF1 h blank else walNoSaveF0 h blank)`
  `theorem walNoSaveR_F (h : WalH GF) (blank e : Bool) : walNoSaveR h blank e ⊢ walNoSaveF h blank`.
  The row: `… ⌝ ∗ srvWalKeep h ∗ walNoSaveF h blank ∗ dataKeepF h dd blank e ∗` → `… ⌝ ∗ srvWalKeep h ∗
  walNoSaveR h blank e ∗ dataKeepF h dd blank e ∗`. So: `walNoSaveF0` at `¬e` (blank either way) and at `e ∧ ¬blank`;
  `walNoSaveF1` at `e ∧ blank`, put there by `bootstrapContractK`'s `blank` flip at `wal.Create`'s success (H7).
  `wal_bootResLeftD_splitK`'s post `walNoSaveF h blank` → `walNoSaveR h blank false`. The flip consumes
  `walNoSaveF1 h true` (`walHistH h [] true` lent; `dirDurable`, `walCleanI … h.γ.inc` into `srvFirstPend`).
- **Users that break (as of fb521565ba).** (1) 7 sites in `MemberCrashBoot.lean`: the `srvKeepFirst_alloc` call at
  :365-370 (key `fun a x => srvKeyF … a (fun _ => iprop(True)) x`, `hkr := fun _ _ _ _ hk => ⟨hk.2.2.2.2.1,
  hk.2.2.2.2.2.2⟩`, pattern `⟨Hwbk, %x, %γph, %γt, %a, Hva, #Hkinv, Hph, Htkt⟩`), and :390, :393 (`memberKrOk_keyF …
  a _ x Hkc`), :413, :501, :504, :597 (`iexists γd, γc, γi, a, (fun _ => iprop(True)), x`; :607's `iexact Hva`
  unchanged). (2) 3 sites: `srvKeepFirst_alloc`'s proof (:447 `iexists x; iframe Hct; ipureintro; exact fun k ph hk
  => (hkr _ _ ph k hk).2`), `MemberFirstF0.lean:93` and `MemberFirstF0e.lean:113` (`⟨%x, Htok⟩` → `⟨%x, Htok, -⟩`).
  (4) No proofs use `srvKPayEq` (definition only); the gen arm (`hNSF`, not yet proved) discharges it.
  (6) 4 `unfold walNoSaveF` sites gain `walNoSaveF0 walNoSaveF1` (`WalNoSaveCrash.lean:61, :257`,
  `MemberWalBoot.lean:101`, and in `MemberSlotAlloc.lean` the three proofs at :258/:322/:391, which become
  `iunfold walNoSaveR walNoSaveF0` with the `ileft` dropped). `MemberFirstF0.lean:93` and `MemberFirstF0e.lean:113`
  each add `ihave Hrow := walNoSaveR_F h blank _ $$ Hrow` before `memberAreas_crashLeft`.
- **Reach.** Dist- and server-internal. No axiom's statement mentions or reaches any changed name (text pass over every
  `axiom` declaration, including the bootstrap axioms `wp_proofOne`/`wp_proofRestart`/`wp_proofUnserved`/
  `wp_proof_dist`, whose `bootOkK`/`bootOkRK` don't reach the slot; nothing in `etc/tcb-baseline.txt` or
  `etc/tcb-collections/`). The open laws do reach them: `hNSF` (`NewServer.arm.law` → `srvMemberDir` → `srvKeyF`,
  `srvKeepInv` → `srvKeepAt` → `walNoSaveR`/`F0`/`F1`) and `hBK` (`bootstrap.firstK.law` → `bootstrapContractK` →
  `srvKPayEq`, `srvKeepInv`). So theorem A's hypothesis text changes; neither law is proved yet (H7, hNS). To confirm
  before landing with `etc/tcb-report.py --collection etc/tcb-collections/hns-h4-g7qd.txt` (expected: no `mention`).
- **Decision.** pending coordinator-E.
```

**Collection file for the `nomention` scan** (in the `d6-4a-metaTMR.txt` format):
```
# hNS H4 (4b) (G7 (A), Q-D): the slot's key, rows and the first start's laws, definitions unfolded (`nomention`).
#   etc/tcb-report.py --collection etc/tcb-collections/hns-h4-g7qd.txt   (expected: no `mention` line)
roots .
axioms ^$
nomention srvKeyF
nomention srvKeepAt
nomention srvKeepInv
nomention srvMemberDir
nomention srvKPayEq
nomention bootstrapContractK
nomention walNoSaveF
nomention walNoSaveF0
nomention walNoSaveF1
nomention walNoSaveR
nomention srvFirstPend
```

The flip itself: once `x` is pinned, `srvKeepFirst_lendN` gets `x'' = x` from the key's pin at the row's witness. The new witness `{k with νk}` satisfies `srvKeyF … x` because `rnFreshLendK` gives `νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h`.

Things to check before sending it:
- **E's comment id:** I don't have the #84 id for E choosing (A); it's left as "coordinator-E #84 7498109988 (option (A))".
- **Quantifier order:** the token pin is written `∀ (k : SrvKN GF) (ph : SrvKeepPh), …` to match the area conjunct exactly, not E's `∀ ph k`.
- **Missing draft:** `/shared/tmp/zeldovich-coordinator/nomode-n3/hns/h4-step4-text.md` (cited in STATUS) isn't on this machine, so I couldn't check against n3's own draft of the flip.
- **Opened arm at `e ∧ blank`:** saying `walNoSaveF1` is the only possible arm there rests on the row's existing `γc` tie. `bootstrapContractK` (H7) has to keep that tie.

### Critical Files for Implementation
- /shared/tmp/coord-03/n3-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvKeep.lean
- /shared/tmp/coord-03/n3-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/MemberDir.lean
- /shared/tmp/coord-03/n3-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/FirstContractK.lean
- /shared/tmp/coord-03/n3-read/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/MemberSlotAlloc.lean
- /shared/tmp/coord-03/n3-read/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/MemberCrashBoot.lean