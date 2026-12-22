/- Lean-first (no Rocq counterpart). I-L, I-B. **The opener's first concrete call** (codex-1 stage-1 review, P0: "first
exhibit one call that seeds Pr and Last and survives Finalize"; ledger 2026-12-13, "the opener's first concrete call").

At `bootstrapBackend`'s first open (`bootstrapBackend.lean`, the `false, none` arm), after the apply names `γA` and the
boot backend's physical names `π0` are allocated:

* the batch lock's view-indexed resource is `Pr γB := srvPr γr k0 π0.ls` (`openSeedPr`): the lock's half of the I-L
  counter (the half `lsOwn_alloc` makes and the first start used to drop), at the boot-window arm of `restImg`;
* the private commit row is seeded INSIDE the open callback, at the callback's actual names `(i0, γB)` and
  `π := futPhys π0 γB`: the callback lends the lock generation's floor authority `srvLockQ π0.q π0.m0.1` to
  `srvFloor_seed` (`Last := srvFloorLast π0.q`, `Last D0`, the law at `Pr γB`, `Hk γB`) and then gives the same authority
  to the server's fresh-names update (`snap_create`'s), which puts it in the lock's `metaTMR` (`openSeed_at`,
  `openSeed_snapCreate`);
* the hooks' contract at `Pr`: `hooksOk_server_futR` with the certificate wand at every `Pr` (`lkCertW_frameTrue`) when
  the hooks certify nothing (`openSeed_hooksTrue`); a real `Hk` takes `hooksOk_server_futR`'s `hHs`/`hHk` (the save
  transfer, an interface hypothesis here);
* the call: `wp_openSeed` applies `storage.OpenBackend.spec` at these, in crash mode at the born store's payload
  `kbStageB c γf γb r`;
* `Finalize`: the open's post's commit invariant takes `Finalize`'s credit-free stage bump (`kbStageB_finalize`) with
  `Last Dc` and `Dc` unchanged (`openSeed_finalizeStage`, over `cmtInvKc_updKB_open`), and the lock side's `srvPr` stays
  in the boot window through `Finalize`'s bucket creations (`srvPr_bootWin_insert`).

Stated interface hypothesis (owners: Data/agy-1 and the hook certificate): the stage law `□ ∀ γB, liveStageR c γb γB P W
(Pk γB) (Pr γB) (Hk γB)`. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentStartup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CmtUpdOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveAuL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- I-L. A first start's file input (`bkPreImage`: empty, or `meta` created empty) is in the boot window at every
tracked view. -/
theorem bootWinOk_rbData_pre (P : BParams) {D : Data} (h : bkImage.bkPreImage D) : bootWinOk (rbData P D) := by
  intro n _
  unfold bootBkOk
  rw [rbData_lookup]
  split
  · rcases h with rfl | rfl
    · left; exact GMap.lookup_empty n
    · by_cases e : go_etcd_io.etcd.server.v3.storage.schema.metaName = n
      · subst e; right; left; exact GMap.lookup_insert _ _ _
      · left; rw [GMap.lookup_insert_ne _ _ e]; exact GMap.lookup_empty n
  · left; rfl

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-L. **The server's lock resource at the boot backend's names**: `srvPr` at the lock's half of the I-L counter
`π0.ls` (`(futPhys π0 γB).ls = π0.ls`). -/
def openSeedPr (γr : ReadNames) (k0 : Nat) (π0 : ApplyPhys) (_γB : BNames) (v : GMap GoString BktData) : IProp GF :=
  srvPr γr k0 π0.ls v

/-- I-L. **`srvPr` in the first start's boot window**: the empty committed prefix (`srvRLogLb γr.raft []`), the lock's
counter half at `0`, nothing before the start, stored index `0`, and a boot-window view. -/
theorem srvPr_bootWin (γr : ReadNames) (k0 : Nat) (γls : GName) (v : GMap GoString BktData)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0) (hv : bootWinOk v) :
    srvRLogLb (GF := GF) γr.raft [] ∗ monoNatAuthOwn γls (1 : Qp).half 0 ⊢ srvPr γr k0 γls v := by
  iintro ⟨#Hlb, Hls⟩
  iunfold srvPr
  iexists []
  iframe Hlb Hls
  ipureintro
  exact restImg_of_bootWin hpre hc0 hv

/-- I-L. **`Finalize`'s bucket creations keep `srvPr` in the boot window** (a rest bucket created empty or as its
creator leaves it): the lock side's resource at the view after the write. -/
theorem srvPr_bootWin_insert (γr : ReadNames) (k0 : Nat) (γls : GName) (v : GMap GoString BktData)
    (n : GoString) (x : BktData)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0) (hv : bootWinOk v) (hx : bootBkOk n (some x)) :
    srvRLogLb (GF := GF) γr.raft [] ∗ monoNatAuthOwn γls (1 : Qp).half 0 ⊢ srvPr γr k0 γls (v.insert n x) :=
  srvPr_bootWin γr k0 γls _ hpre hc0 (bootWinOk_insert hv hx)

/-- I-L. **The commit's certificate wand at every lock resource, certifying nothing**: the link's wand gives the lent
`Pr v` back (`lkCertW_true` at a non-trivial `Pr`). -/
theorem lkCertW_frameTrue (γ : ApplyNames) (Lk : TLink GF) (Pr : GMap GoString BktData → IProp GF) :
    ⊢ lkCertW γ Lk Pr (fun _ _ => iprop(True)) := by
  iunfold lkCertW
  iintro !> %v Hv
  iunfold commitLkW
  iintro %s %m %_ %_ %_ HL
  imodintro
  iframe HL
  isplitl [Hv]
  · iexact Hv
  imodintro; itrivial

end defs

section seed
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-B. The born store's crash mode at the payload `kbStageB c γf γb r`. -/
def openSeedMd (c : DataNU) (γf γb : GName) (r : Option Nat) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) : BModeF HasLC.hasLC GF :=
  .crash (kbStageB c γf γb r) IC Out gic gout γt (gqOf γt) rfl (fun _ _ => inferInstance)

/-- I-L, I-B. The server's batch-lock resource at the boot backend's names (`bootstrapBackend`'s `Pk`). -/
abbrev openSeedPk (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (γB : BNames) : IProp GF :=
  batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB))

/-- I-L. Initialize the batch lock from the received file at the receiver's
start window. The caller keeps the other half of the same counter for the
apply link. The image certificate supplies the prefix and the bucket contents. -/
theorem srvPr_recv (γr : ReadNames) (k0 : Nat) (d : mvcc.KBReal) (D : Data) (j : w64)
    (γls : GName) (hpre : γr.raft.pre = []) (hstart : γr.raft.ai0 = W64 0)
    (hc0 : γr.kv.c0 = W64 0) (hch : γr.kv.ch0 = apply.alarmChain true false false)
    (hlog0 : γr.kv.log0 = [[], []]) :
    srvImageM (GF := GF) γr.raft.raft j D ∗ srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗
      monoNatAuthOwn γls (1 : Qp).half (uint.nat j) ⊢ srvPr γr k0 γls (rbData d.P D) := by
  iintro ⟨#Himg, #Hlog, #Hkv, Hls⟩
  ihave %hmt := kvInv_mt γr.raft γr.kv $$ Hkv
  iunfold srvImageM at Himg
  iunfold srvImageOn at Himg
  icases Himg with ⟨⟨%k, %hk, #Hdb⟩, -⟩
  iunfold dbImageOn at Hdb
  icases Hdb with ⟨%A, %u, #Hlb, %him, -⟩
  have er : γr.raft = ⟨γr.raft.raft, [], W64 0⟩ := by rw [← hpre, ← hstart]
  ihave #HA : srvRLogLb (GF := GF) γr.raft A $$ []
  · rw [er]; iexact Hlb
  ihave %hbk := restModelAt_bk_inv γr k0 A (by simp [hc0, hstart]) $$ [Hlog HA]
  · iframe Hlog HA
  obtain ⟨hlen, ⟨_, _, hr, ha⟩, _⟩ := him
  have he : uint.nat j = A.length := by
    simp only [show uint.Z (W64 0) = 0 from rfl, Int.zero_add] at hlen
    word
  iunfold srvPr
  iexists A
  iframe HA
  isplitl [Hls]
  · rw [← he]; iexact Hls
  ipureintro
  obtain ⟨h0, h1, h2, h3⟩ := hk
  have hf : kvFold k A = kvFold γr.kv A := by
    unfold kvFold; rw [h0, h1, h2, hc0, hch, hlog0]
  left
  constructor
  · obtain ⟨f, hft, hb⟩ := hr
    simp only [List.nil_append] at hft hb
    have ht : kvLeases k A = kvLeases γr.kv (γr.raft.pre ++ A) := by
      unfold kvLeases; rw [hpre, List.nil_append, hf]
    rw [ht, h3, ← hmt] at hft
    refine ⟨f, hft, fun n hn hna => ?_⟩
    rw [rbData_real_lookup d D n hn, hb n hn hna, ht, restLeasesWith_bk_congr _ _ _ _ hbk,
      hpre, List.nil_append, hc0, h0]
  · have hae : kvAuth k A = (srvImgModelOn γr A).2.2.2.2 := by
      unfold kvAuth
      rw [hf]
      unfold kvFold claimMask
      exact kvRaftOfOn_claimMaskFrom_fst _ _ _ _ _ _ rfl
    rw [hae] at ha
    exact authBucketsAt_rbData d D _ ha

/-- I-L, I-B. The open callback at the actual names. First start supplies
the boot window and live install supplies the received image's committed
view. Lend the floor authority to the commit seed before giving it to the
server's fresh-names update. -/
theorem openSeed_at (c : DataNU) (γf γb : GName) (r : Option Nat) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (hP : ciKeys P) (W : IProp GF) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (K : BNames → IProp GF) (γr : ReadNames) (k0 : Nat)
    (Hk : BNames → Data → IProp GF) (D : Data) (hm : metaIs D π0.m0) :
    ⊢ □ (∀ γB : BNames, liveStageR c γb γB P W (openSeedPk c.cl γA π0 P Ir Q γB) (openSeedPr γr k0 π0 γB) (Hk γB)) -∗
      srvPr (GF := GF) γr k0 π0.ls (rbData P D) -∗ srvLockQ π0.q π0.m0.1 -∗
      -- (D67 step 2c) with the client's half of the committed hook keys in and its law out (`snap_create`'s)
      (srvLockQ π0.q π0.m0.1 -∗ ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ openSeedPk c.cl γA π0 P Ir Q γB ∗ K γB ∗ hkcLaw γB P W (openSeedPk c.cl γA π0 P Ir Q γB)) -∗
      ∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W ∗ openSeedPk c.cl γA π0 P Ir Q γ ∗ K γ ∗
        kbIcMR P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q)
          ((openSeedMd c γf γb r IC Out gic gout γt).at i0) γ D (openSeedPr γr k0 π0 γ) (Hk γ) ∗
        openSeedPr γr k0 π0 γ (rbData P D) ∗ hkcLaw γ P W (openSeedPk c.cl γA π0 P Ir Q γ) := by
  iintro #Hst Hpr HQ Hmk %i0 %γ Hin
  ihave #Hstγ := Hst $$ %γ
  icases srvFloor_seed c γf γb r γA (futPhys π0 γ) γ P hP W (Ir γ) (Q γ) (openSeedPr γr k0 π0 γ) (Hk γ) D hm
    $$ [HQ Hstγ] with ⟨HQ, %Last, %hLt, HL0, #Hlaw⟩
  · iframe HQ Hstγ
  imod Hmk $$ HQ %γ Hin with ⟨HW, HPk, HK, Hhl⟩
  imodintro
  iframe HW HPk HK Hhl
  isplitr [Hpr]
  · isimp only [openSeedMd, BModeF.at, kbIcMR]
    iexists Last
    iframe HL0
    isplitr
    · ipureintro; exact hLt
    iintro !> -
    iapply cmtLastLawRLC_of_cmtLastLawR
    iexact Hlaw
  iunfold openSeedPr; iexact Hpr

/-- I-L, I-B. **`bootstrapBackend`'s own fresh-names update fits `openSeed_at`'s `Hmk`**: `snap_create` at the
first start's resources, with the floor authority left as the wand's argument (the authority the first start allocates
at `π0.q`, `srvLockQ_alloc`), so the callback can lend it to the seed first. -/
theorem openSeed_snapCreate (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) :
    ⊢ □ (∀ (π : ApplyPhys) (γB : BNames) (P : BParams) (D : Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        hkOwn γB (hkData P D) -∗ bFresh γB -∗
        hkOwn γB (hkData P D) ∗ bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) -∗
      (⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
      inv applyN (consInv (GF := GF) γA TRow.triv Lk) -∗ token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗ (∀ γB : BNames, Ir γB) -∗ (∀ γB : BNames, Q γB π0.m0.1) -∗
      (srvLockQ π0.q π0.m0.1 -∗ ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ openSeedPk cl γA π0 P Ir Q γB ∗ snapOpenK cl γA π0 P D Ir Q γB ∗ hkcLaw γB P W (openSeedPk cl γA π0 P Ir Q γB)) := by
  iintro #HmS #Hpr #Hinv Hpd Hmt Hck HW HIr HQ HL
  iapply (snap_create (Rw := TRow.triv) cl γA π0 P D W hm hr hP hrs (Lk := Lk) (Ir := Ir) (Q := Q))
    $$ HmS Hpr Hinv Hpd Hmt Hck HW HIr HQ HL

/-- I-B, I-L. **The hooks' contract at `Pr := openSeedPr`, certifying nothing** (`Hk := True`): `hooksOk_server_futR`
with the trivial save certificate and `lkCertW_frameTrue`. A real `Hk` uses `hooksOk_server_futR` with the save
transfer (`hHs`, `hHk`, `lkCertW` at its `Hc`). -/
theorem openSeed_hooksTrue
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (Lk : TLink GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA TRow.triv Lk) ⊢
      hooksOk P (fun _ => W) (openSeedPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) (fun _ _ => iprop(True)) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8⟩
  iapply (hooksOk_server_futR (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA π0 ci P
    (fun _ => W) bh lgh hP hH (openSeedPr γr k0 π0) (fun _ _ _ => iprop(True)) (fun _ _ => iprop(True))
    (fun _ _ => iprop(True)) (fun _ _ _ _ => by iintro _; iintro !>; itrivial)
    (fun _ _ _ _ => by iintro _; iintro !>; itrivial) Lk Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply lkCertW_frameTrue

set_option maxHeartbeats 800000 in
/-- I-L, I-B. **The concrete call**: `storage.OpenBackend(cfg, hooks)` at `bootstrapBackend`'s first open, in the born
store's crash mode, at `Pr := openSeedPr γr k0 π0` and the caller's `Hk`, with the callback of `openSeed_at`. The
post's commit invariant (`openOutM`'s `cmtInvKc`) holds the private row seeded at `D` and its law at `Pr`/`Hk`. -/
theorem wp_openSeed [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface)
    (c : DataNU) (γf γb : GName) (r : Option Nat) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (hP : ciKeys P) (W : IProp GF) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (K : BNames → IProp GF) (γr : ReadNames) (k0 : Nat)
    (Hk : BNames → Data → IProp GF) (D : Data) (hm : metaIs D π0.m0) (hpreD : bkImage.bkPreImage D)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hcfg : storage.dbOpensOk ∧ storage.openMmapOk cfg ∧ P.WfAt D ∧ P.limit = storage.openLimit cfg ∧
      cfg.DataDir'.length < 2 ^ 60) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P (fun _ => W)
        (openSeedPk c.cl γA π0 P Ir Q) (openSeedMd c γf γb r IC Out gic gout γt) -∗
      zapLoggerOk cfg.Logger' -∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') -∗
      ⌜EtcdVerifyOff (GF := GF)⌝ -∗
      hooksOk P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) h (openSeedPr γr k0 π0) Hk -∗
      □ (∀ γB : BNames, liveStageR c γb γB P W (openSeedPk c.cl γA π0 P Ir Q γB) (openSeedPr γr k0 π0 γB) (Hk γB)) -∗
      srvRLogLb (GF := GF) γr.raft [] -∗ monoNatAuthOwn π0.ls (1 : Qp).half 0 -∗ srvLockQ π0.q π0.m0.1 -∗
      -- (D67 step 2c) with the client's half of the committed hook keys in and its law out (`snap_create`'s)
      (srvLockQ π0.q π0.m0.1 -∗ ∀ γB : BNames, hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ openSeedPk c.cl γA π0 P Ir Q γB ∗ K γB ∗ hkcLaw γB P W (openSeedPk c.cl γA π0 P Ir Q γB)) -∗
      WP (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h)) {{ v,
        ∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          ⌜v = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
          srvFloorLast π0.q D ∗
          newPostKM γ P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) K b D (some i0) (openSeedPr γr k0 π0) Hk ∗
          cmtInvKc γ P W (openSeedPk c.cl γA π0 P Ir Q γ) (kbStageB c γf γb r) IC Out gic gout γt
            (Hk γ) (openSeedPr γr k0 π0 γ) }} := by
  iintro #Hpkg Hfile #Hzl Hg %Hvoff #Hh #Hst #Hlb Hls HQ Hmk
  icases srvFloor_open π0.q D π0.m0 hm $$ HQ with ⟨HQ, #HLD⟩
  ihave Hpr := srvPr_bootWin γr k0 π0.ls (rbData P D) hpre hc0 (bootWinOk_rbData_pre P hpreD) $$ [$Hlb $Hls]
  ihave Hcb := openSeed_at c γf γb r IC Out gic gout γt γA π0 P hP W Ir Q K γr k0 Hk D hm
    $$ Hst Hpr HQ Hmk
  wp_apply (hOB cfg h P D (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) K (openSeedMd c γf γb r IC Out gic gout γt)
    Qc Qo (openSeedPr γr k0 π0) Hk) $$ [Hfile Hg Hcb] as %b %γ %i0 ⟨Hnew, -, -, Hout⟩
  · iframe Hfile
    iunfold storage.openPreR
    iframe Hzl Hg Hh Hcb
    ipureintro; exact ⟨hcfg, Hvoff⟩
  iexists b, γ, i0
  isplitr; · ipureintro; rfl
  isimp only [openSeedMd, BModeF.at, BMode.tagOf, storage.openOutM] at Hnew Hout
  icases Hout with ⟨#Hci, -, -⟩
  iframe Hnew Hci HLD

/-- I-L, I-B. **The seeded row survives `Finalize`'s stage bump** (`0 → 2`, `kbStageB_finalize`, credit-free): over the
open's commit invariant at `Pr := openSeedPr`, with `bOpen` and `notCrashed`, the update runs inside the running record
(`cmtInvKc_updKB_open`), `Last Dc` and `Dc` kept; the stage share and the pre-finalize row come back at `2`. -/
theorem openSeed_finalizeStage (c : DataNU) (γf γb γpf : GName) (r : Option Nat) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName) (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (q : Qp) (E : CoPset)
    (hE : (↑cmtN : CoPset) ⊆ E) :
    ⊢ cmtInvKc γ P W Pk (kbStageB c γf γb r) IC Out gic gout γt Hk Pr -∗
      bOpen γ q -∗ notCrashed -∗ monoNatAuthOwn γb (1 : Qp).half 0 -∗ token γpf ={E}=∗
      bOpen γ q ∗ notCrashed ∗ monoNatAuthOwn γb (1 : Qp).half 2 ∗ preFinB γpf γb 2 := by
  iintro #Hci Ho Hnc Hb Ht
  iapply (cmtInvKc_updKB_open γ P W Pk i0 (kbStageB c γf γb r) IC Out gic gout γt Hk Pr q E hE
    iprop(monoNatAuthOwn γb (1 : Qp).half 0 ∗ token γpf)
    iprop(monoNatAuthOwn γb (1 : Qp).half 2 ∗ preFinB γpf γb 2)
    (fun Dl Dn => by
      iintro HK ⟨Hb, Ht⟩
      imod kbStageB_finalize c γf γb γpf r Dl Dn 0 (by omega) $$ Hb HK Ht with ⟨Hb, HK, Hpf⟩
      imodintro
      iframe HK Hb Hpf)) $$ Hci Ho Hnc
  iframe Hb Ht

open Classical in
/-- I-F, I-B, I-L. **The opener's outputs feed codex-1's startup writer** (`startup_create_finalize`, il-commit
9ebdc318f02): the open's backend names `γB` and the private row it seeded at the opened data (`srvFloorLast π0.q D`,
`wp_openSeed`'s post, the same family as the commit invariant's `Last`), with the born store's stage at `0`, `dsKBF` on
the first pair and the `Finalize` token, give the stage at `2`, the payload at the same cap, the gate pin on `γB` and
`Last` at the data after `Meta`'s commit and `Finalize` (`srvFloorLast π0.q S`: the seeded family, advanced). -/
theorem openSeed_startup (c : DataNU) (γf γb γpf : GName) (r : Option Nat) (π0 : ApplyPhys) (γB : BNames)
    (st : BSess) (hD : preCreateB st.S) :
    let S := (st.create mvcc.metaBI).S
    srvFloorLast (GF := GF) π0.q st.S ∗ monoNatAuthOwn γb 1 0 ∗ dsKBF c γf r st.S st.S ∗ token γpf ==∗
      ∃ γc δ : GName, monoNatAuthOwn γb (1 : Qp).half 2 ∗
        kbStageB c γc γb r st.S S ∗ floorRowB γf γc ∗ bootOpened γb ∗
        preFinB γpf γb 2 ∗ srvFloorLast π0.q S ∗ gatePin δ γB γb ∗
        □ (∀ D : Data, batchGate δ γB D) := by
  intro S
  iintro ⟨#HL, Ha, HK, Ht⟩
  iapply (startup_create_finalize c γf γb γpf r γB π0.q st hD)
  iframe Ha HK Ht HL

end seed

end Perennial.EtcdGrove.etcd_dist.Skel
