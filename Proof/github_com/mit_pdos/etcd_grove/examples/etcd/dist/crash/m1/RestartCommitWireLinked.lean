/-
I-B, I-L, I-F. **Restart commit wiring with `w := some lw` over Option B `cmtLastLawRLC`** (#92 7707564162, 7707871728, 7709139298):
* **Mirror-derived startup index (no `Pr` on raw map):**
  - `obsInX_rtMeta_mt`: reads `metaIs S (metaIdx S, metaTermOf S) ∧ metaIdx S = mi` from `obsInX`
    over `batchLockInv ... (rtMeta ...)` and `ghostVar π.mt q mi`.
  - `obsInX_preSwap_metaIdx_eq`: before `wp_ci_swapBoot_au`, derives `metaIdx S = metaIdx D` from
    `obsInX` + `ghostVar π.mt q π.m0.1` + `metaIs D π.m0`.
  - `obsInX_postSwap_prePub_metaIdx_eq`: after `wp_ci_swapBoot_au` and before `crPublish`, opens
    `consInv` at `crLink`, uses `dghostVar lw ql none` to select `consLk`'s left arm (`s.p = π.m0.1`),
    and derives `metaIdx S = metaIdx D` from `obsInX` + `consInv`'s `π.mt` mirror.
* **`srvPrI`-preserving live published reader:**
  - `il_commitI`: twin of `il_commit` preserving `srvPrI γr k0 γls v` unchanged.
  - `SnapshotRow.readSavedI`: twin of `SnapshotRow.readSaved` over `crLink` and
    `rtMeta ... ∗ heldAt ... (batchWrites ...) (savedWrites ...)` preserving `srvPrI`.
* **Unified `w := some lw` restart observer & real Option B `cmtLastLawRLC` producer:**
  - `restartWireGuard`: 100% `Timeless` 3-phase lifecycle guard (pre-swap, post-swap pre-publish,
    post-publish unretired with `ghostVar nm.γlend (1/4) false` refuting `lentAt nm s`).
  - `restartWireInv` (`_alloc`, `_handoff`, `_to_kvs`, `_crPublish`, `_access`): carries
    `dghostVar lw (1/4) none` in the pre-pub arm alongside `restartPrePubBody` so `restartWireGuard`
    remains `Timeless` (`writer_payload_access`-compatible) while reusing `restartPrePubBody`,
    `restartPublished (some lw)`, `restartPrePubBody_obsInX_hkSavedRows`, and `crPublishAtQ`.
  - `restartPrePubInv_obs_wired_lc`: calls `RestartInterval2Linked.restartPrePubInv_access` directly
    at `w := some lw` and Option B's `£ 1`, branching BEFORE needing `metaIdx S = metaIdx D`.
  - `restartCommitLaw_wired_lc`: lifts the unified `w := some lw` observer directly into Option B's
    real `cmtLastLawRLC` at `Pkh` (`rtMeta ... ∗ heldAt ...`), `srvPrI`, `openSeedHkI`, and
    `savedLast`, with zero edits to shared backend or `RestartInterval2Linked.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartInterval2Linked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSelRt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api srvApi

section restartWire
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem top_ns_in_cmt_mask_wire (bk : mvcc.KBReal) (path : GoString)
    (hns : bk.γB.db.ns = dbNs path) (s : String)
    (h1 : s ≠ "etcdBackendDb") (h2 : s ≠ "backend") :
    (↑(nroot .@ s) : CoPset) ⊆ (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN := by
  intro p hp
  rw [hns]
  have hd1 : (↑(nroot .@ s) : CoPset) ## ↑(dbNs path) :=
    ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot h1)
  have hd2 : (↑(nroot .@ s) : CoPset) ## ↑cmtN :=
    ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot h2)
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
    fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩

private theorem w64_eq_of_uintZ {a b : w64} (h : uint.Z a = uint.Z b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  unfold uint.Z at h
  omega

private theorem savedObs_wire (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (d : mvcc.KBReal)
    (Ir : IProp GF) (Q U : w64 → IProp GF) (S : backend.Data) (X : backend.VData) :
    backend.obsInX d.γB d.P (mvccW d.gx)
      (batchLockInv γ (fun mm => iprop(rtMeta cl r γ.ph d.γB d.P Ir Q mm ∗ U mm.1))) S X ⊣⊢
    backend.obsInX d.γB d.P (mvccW d.gx)
      (batchLockInv γ (rtMeta cl r γ.ph d.γB d.P Ir (fun i => iprop(Q i ∗ U i)))) S X := by
  unfold backend.obsInX batchLockInv rtMeta
  simp only
  constructor
  · iintro ⟨HW, ⟨%m, Hm, ⟨⟨Hd, Hi, HL, HQ⟩, HF⟩, Hend⟩, Ht⟩
    isplitl [HW]; · iexact HW
    isplitr [Ht]; rotate_left; · iexact Ht
    iexists m; iframe Hm Hend Hd Hi HL HQ HF
  · iintro ⟨HW, ⟨%m, Hm, ⟨Hd, Hi, HL, HQ, HF⟩, Hend⟩, Ht⟩
    isplitl [HW]; · iexact HW
    isplitr [Ht]; rotate_left; · iexact Ht
    iexists m; iframe Hm Hend Hd Hi HL HQ HF

/-! ### 1. Deriving `metaIdx S = metaIdx D` from `obsInX` + `π.mt` mirror (never `Pr` on raw map) -/

/-- I-L. Extract `metaIs S (metaIdx S, metaTermOf S) ∧ metaIdx S = mi` from `obsInX` over
`batchLockInv (γA.withPh π) (rtMeta ...)` and any share `q` of `π.mt`. Returns both unchanged. -/
theorem obsInX_rtMeta_mt (cl : Cluster) (tag : Option Nat) (γA : ApplyNames) (π : ApplyPhys)
    (bk : mvcc.KBReal) (hP : ciKeys bk.P) (Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) (q : Qp) (mi : w64) :
    obsInX (GF := GF) bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta cl tag π bk.γB bk.P Ir Q)) S X ∗
      ghostVar π.mt q mi ⊢
    obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta cl tag π bk.γB bk.P Ir Q)) S X ∗
      ghostVar π.mt q mi ∗ ⌜metaIs S (metaIdx S, metaTermOf S) ∧ metaIdx S = mi⌝ := by
  iintro ⟨Ho, Hmi⟩
  have hrt := obs_rtMeta cl tag (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X
  icases hrt.1 $$ Ho with ⟨HoM, #Hds⟩
  icases obsInX_mt cl γA π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X q mi $$ [$HoM $Hmi]
    with ⟨HoM, Hmi, %hmeta⟩
  iframe Hmi
  isplitl [HoM]
  · iapply hrt.2; iframe HoM Hds
  ipureintro; exact hmeta

/-- I-L. **Pre-swap startup index derivation**: before `wp_ci_swapBoot_au`, `π.mt` is not yet in
`consInv`; combining `obsInX` with a share `ghostVar π.mt q π.m0.1` derives `metaIdx S = metaIdx D`
directly from the mirror (never from `Pr` on the raw map). -/
theorem obsInX_preSwap_rtMeta_metaIdx_eq (cl : Cluster) (tag : Option Nat) (γA : ApplyNames) (π : ApplyPhys)
    (bk : mvcc.KBReal) (hP : ciKeys bk.P) (Ir : IProp GF) (Q : w64 → IProp GF)
    (D S : Data) (X : VData) (q : Qp) (hm : metaIs D π.m0) :
    obsInX (GF := GF) bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta cl tag π bk.γB bk.P Ir Q)) S X ∗
      ghostVar π.mt q π.m0.1 ⊢
    obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta cl tag π bk.γB bk.P Ir Q)) S X ∗
      ghostVar π.mt q π.m0.1 ∗ ⌜metaIdx S = metaIdx D⌝ := by
  iintro ⟨Ho, Hmi⟩
  icases obsInX_rtMeta_mt cl tag γA π bk hP Ir Q S X q π.m0.1 $$ [$Ho $Hmi] with ⟨Ho, Hmi, %hmeta⟩
  iframe Ho Hmi
  ipureintro
  rw [hmeta.2, metaIdx_of_metaIs hm]

/-- I-L. **Post-swap, pre-publication startup index derivation**: after `wp_ci_swapBoot_au` and
before `crPublish`, open `inv applyN (consInv γA Rw (crLink γr lw k0 γil))` (timeless, 0 later
credits); `ghostVar γA.cur q πs` pins `consInv`'s physical names to `πs`, `dghostVar lw ql none`
excludes `consLk`'s `latePub lw nm` arm (forcing `s.p = πs.m0.1`), `batchLockInv`'s `token γA.pend`
forces `s.pending = false` so `πs.m0.1 ≤ mi ≤ s.p`, and `obsInX` + `consInv`'s `π.mt` mirror
gives `metaIdx S = mi = π.m0.1 = metaIdx D` (never reading `Pr` on the raw map). -/
theorem obsInX_postSwap_prePub_metaIdx_eq
    (cl : Cluster) (tag : Option Nat) (γA : ApplyNames) (π πs : ApplyPhys)
    (hmt : πs.mt = π.mt) (hm0 : πs.m0.1 = π.m0.1) (hpend : πs.pend = π.pend)
    (bk : mvcc.KBReal) (hP : ciKeys bk.P) (Ir : IProp GF) (Q : w64 → IProp GF)
    (Rw : TRow GF) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (D S : Data) (X : VData) (q : Qp) (ql : Qp) (hm : metaIs D π.m0)
    (E : CoPset) (hE : (↑applyN : CoPset) ⊆ E) :
    inv applyN (consInv (GF := GF) γA Rw (crLink γr lw k0 γil)) ∗
      ghostVar γA.cur q πs ∗
      dghostVar lw (DFrac.own ql) (none : Option SrvLate) ∗
      obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta cl tag π bk.γB bk.P Ir Q)) S X ⊢
    |={E}=>
      ghostVar γA.cur q πs ∗
      dghostVar lw (DFrac.own ql) (none : Option SrvLate) ∗
      obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta cl tag π bk.γB bk.P Ir Q)) S X ∗
      ⌜metaIdx S = metaIdx D⌝ := by
  iintro ⟨#Hinv, Hcur, Hlw, Ho⟩
  imod inv_acc hE $$ Hinv with ⟨>Hci, Hclose⟩
  iunfold consInv at Hci
  icases Hci with ⟨%πc, %l, %s, %mi, %w, HcurC, HC, Hrest, #HRw, HL⟩
  icases ghostVar_agree γA.cur _ _ _ _ $$ Hcur HcurC with %hπeq
  subst πc
  -- `dghostVar lw (DFrac.own ql) none` refutes `consLk`'s published right arm (`latePub lw nm`)
  iunfold consLk at HL
  icases HL with (⟨HB, Hls, %hsp⟩ | ⟨#Hbe, HIL⟩)
  rotate_left
  · isimp only [crLink, writerLink, writeLink, revisionLink, srvLink] at HIL
    icases HIL with ⟨⟨(⟨⟨%nm, #Hpub, -⟩, -⟩ | ⟨%nm, #Hpub, -⟩), -⟩, -⟩
    · iunfold latePub at Hpub
      icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hpub with %hcon
      exact absurd hcon (by intro h; cases h)
    · iunfold latePub at Hpub
      icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hpub with %hcon
      exact absurd hcon (by intro h; cases h)
  -- `batchLockInv` holds `token γA.pend`, forcing `s.pending = false` and `mi = πs.m0.1`
  have hrt := obs_rtMeta cl tag (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X
  icases hrt.1 $$ Ho with ⟨HoM, #Hds⟩
  icases HC with (HA | HF)
  · iunfold consInvAt at HA
    icases HA with ⟨HciIdx, Hst, HmtC, Hwr, %hkne, %hkeq, %hm0le, Hfl, Hfz, Hhkc, %hwnz⟩
    -- Extract `token γA.pend` from `obsInX` to refute `s.pending = true`
    iunfold obsInX at HoM
    icases HoM with ⟨HW, Hb, Hv, Hd, Hh, Hr, Hf⟩
    iunfold batchLockInv at Hb
    icases Hb with ⟨%mm, HmtB, HTM, Hpend, Hreg, Hterm⟩
    iunfold flightInv at Hfl
    cases hpd : s.pending
    case true =>
      isimp only [hpd] at Hfl
      icases Hfl with ⟨Hpend', -⟩
      ihave Hpend'' : token (γA.withPh π).pend $$ [Hpend']
      · iExactEq Hpend'; exact congrArg token hpend
      iexfalso; iapply token_exclusive (γA.withPh π).pend $$ Hpend Hpend''
    isimp only [hpd] at Hfl
    icases Hfl with %hstOk
    -- Derive `mi = πs.m0.1` from `stOk` and `hsp : s.p = πs.m0.1`
    have hmiEq : mi = πs.m0.1 := by
      have hm0le' : uint.Z πs.m0.1 ≤ uint.Z mi := hm0le
      have hsp' : s.p = πs.m0.1 := hsp
      by_cases hk0 : s.k = W64 0
      · exact hkeq hk0
      · have hle1 : uint.Z mi ≤ uint.Z s.k := hkne hk0
        have hce : ciEff (γA.withPh πs) s.k = s.k := by unfold ciEff; rw [ite_eq_right (fun h => absurd h hk0)]
        have hle2 : uint.Z s.k ≤ uint.Z s.p := by rw [← hce]; exact hstOk.2
        rw [hsp'] at hle2
        exact w64_eq_of_uintZ (by omega)
    -- Reassemble `HoM` and read `metaIdx S = mi` via `obsInX_mt`
    ihave HoM : obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (metaTMR cl π bk.γB bk.P Ir Q)) S X $$ [HW HmtB HTM Hpend Hreg Hterm Hv Hd Hh Hr Hf]
    · iunfold obsInX; iframe HW Hv Hd Hh Hr Hf
      iunfold batchLockInv; iexists mm; iframe HmtB HTM Hpend Hreg Hterm
    ihave HmtC' : ghostVar π.mt (1 : Qp).half mi $$ [HmtC]
    · iExactEq HmtC; exact congrArg (fun g => ghostVar g _ _) hmt
    icases obsInX_mt cl γA π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X (1 : Qp).half mi
        $$ [$HoM $HmtC'] with ⟨HoM, HmtC', %hmeta⟩
    ihave HmtC : ghostVar (γA.withPh πs).mt (1 : Qp).half mi $$ [HmtC']
    · iExactEq HmtC'; exact congrArg (fun g => ghostVar g _ _) hmt.symm
    imod Hclose $$ [HcurC HciIdx Hst HmtC Hwr Hfz Hhkc Hrest HB Hls] with -
    · inext; iunfold consInv; iexists πs, l, s, mi, w
      iframe HcurC Hrest HRw
      isplitr [HB Hls]
      · ileft; iunfold consInvAt; iframe HciIdx Hst HmtC Hwr Hfz Hhkc
        iunfold flightInv; rw [hpd]
        ipureintro; exact ⟨hkne, hkeq, hm0le, hstOk, hwnz⟩
      · iunfold consLk; ileft; iframe HB Hls; ipureintro; exact hsp
    imodintro
    iframe Hcur Hlw
    isplitl [HoM]
    · iapply hrt.2; iframe HoM Hds
    ipureintro
    rw [hmeta.2, hmiEq, hm0, metaIdx_of_metaIs hm]
  · iunfold consFrozen at HF
    icases HF with ⟨HciIdx, Hst1, Hst2, HmtC, Hwr, %hf, Hhkc, %hwnz⟩
    have hmiEq : mi = πs.m0.1 := by
      have hm0le' : uint.Z πs.m0.1 ≤ uint.Z mi := hf.2.1
      have hsp' : s.p = πs.m0.1 := hsp
      have hle2 : uint.Z (ciEff (γA.withPh πs) s.k) ≤ uint.Z s.p := hf.2.2.2.2.2
      rw [← hf.1, hsp'] at hle2
      exact w64_eq_of_uintZ (by omega)
    ihave HmtC' : ghostVar π.mt (1 : Qp).half.half mi $$ [HmtC]
    · iExactEq HmtC; exact congrArg (fun g => ghostVar g _ _) hmt
    icases obsInX_mt cl γA π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X (1 : Qp).half.half mi
        $$ [$HoM $HmtC'] with ⟨HoM, HmtC', %hmeta⟩
    ihave HmtC : ghostVar (γA.withPh πs).mt (1 : Qp).half.half mi $$ [HmtC']
    · iExactEq HmtC'; exact congrArg (fun g => ghostVar g _ _) hmt.symm
    imod Hclose $$ [HcurC HciIdx Hst1 Hst2 HmtC Hwr Hhkc Hrest HB Hls] with -
    · inext; iunfold consInv; iexists πs, l, s, mi, w
      iframe HcurC Hrest HRw
      isplitr [HB Hls]
      · iright; iunfold consFrozen; iframe HciIdx Hst1 Hst2 HmtC Hwr Hhkc
        ipureintro; exact ⟨hf, hwnz⟩
      · iunfold consLk; ileft; iframe HB Hls; ipureintro; exact hsp
    imodintro
    iframe Hcur Hlw
    isplitl [HoM]
    · iapply hrt.2; iframe HoM Hds
    ipureintro
    rw [hmeta.2, hmiEq, hm0, metaIdx_of_metaIs hm]

/-! ### 2. `srvPrI`-preserving live published reader (`SnapshotRow.readSavedI`, reusing `il_commitI`) -/

/-- I-L. Twin of `SnapshotRow.readSaved` over `crLink` preserving `srvPrI γr k0 γ.ph.ls v`
unchanged. -/
theorem SnapshotRow.readSavedI
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (d : mvcc.KBReal) (ρ : GName) (γ : ApplyNames) (r : Option Nat)
    (Ir : IProp GF) (Q : w64 → IProp GF) (hP : ciKeys d.P)
    (S : backend.Data) (X : backend.VData) (s : ApplyState) (mi : w64) (w : Bool)
    (lw γil : GName) (k0 : Nat)
    (hz : γr.raft.ai0 = W64 0) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let base := rtMeta γr.raft.raft.cl r γ.ph d.γB d.P Ir Q
    let TM := fun mm : MetaCI => iprop(base mm ∗ etcd_dist.Skel.heldAt γ
      (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) mm.1)
    let O := backend.obsInX d.γB d.P (mvccW d.gx) (batchLockInv γ TM) S X
    let C := iprop(consInvAt γ s mi w ∨ consFrozen γ s mi w)
    let v := backend.rbData d.P S
    let L := consLk γ (crLink γr lw k0 γil) s
    let R := iprop(C ∗ srvPrI γr k0 γ.ph.ls v ∗ O)
    kvStoreInv kv γm γr on nm.γs ∗ □ SnapshotRow.timer γm d ρ ∗ srvRaftLogInv γr.raft ∗
      latePub lw nm ∗ L ∗ R
      ={E}=∗ R ∗ ((L ∗ (applyRetired γ ∨ srvRetired ρ ∨ hkSavedRows γr k0 S)) ∨
        (lentAt nm s ∗ (lentAt nm s -∗ L))) := by
  intro base TM O C v L R
  unfold R C O L
  iintro ⟨Hkv, #Htimer, #Hraft, #Hpub, HL, HC, Hpr, Ho⟩
  icases crPeek γ γr lw k0 γil s nm $$ [$Hpub $HL] with (⟨%h, -⟩ | ⟨HL, Hlast, %A, #HA, %ha, Hcr⟩ | Hlent)
  · iunfold backend.obsInX at Ho
    icases Ho with ⟨-, Hb, -⟩
    icases batchLockInv_ready γ TM s mi w $$ [$Hb $HC] with ⟨-, -, %hpd, -⟩
    simp [hpd] at h
  rotate_left
  · imodintro
    isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
    iright; iexact Hlent
  icases writerLink_opened γ γr lw k0 γil s nm $$ [$Hpub $HL] with ⟨HL, Hrest⟩
  ihave #Hreclose : iprop(□ (ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∗
      lastWriteHalf γ.ph.q s.eff ∗ consLk γ (srvLink γr.raft.raft lw) s ∗
      restLinkAt γr k0 γ.ph.ls s -∗ L)) $$ []
  · iintro !> ⟨Hcr, Hlast, HL, Hrest⟩
    iapply revPut γ γr lw k0 γil s nm A ha
    iframe Hpub HA Hlast
    isplitr [Hcr]; rotate_left
    · ileft; iexact Hcr
    iapply writerLink_close_opened γ γr lw k0 γil s nm
    iframe Hpub HL Hrest
  icases srvLink_open γ γr.raft.raft lw nm s $$ [$Hpub $HL] with ⟨Hix, Hclose⟩
  icases Hix with (⟨Hix, Hf, Hslot⟩ | Hlent)
  rotate_left
  · imodintro
    isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
    iright; iframe Hlent
    iintro Hlent
    iapply Hreclose
    iframe Hcr Hlast Hrest
    iapply Hclose $$ %s
    iright; iexact Hlent
  iunfold backend.obsInX at Ho
  icases Ho with ⟨HW, Hb, Htail⟩
  icases batchLockInv_saved γ base lw s mi w $$ [$Hb $HC $Hlast] with ⟨Hsaved, Hb, HC, Hlast⟩
  ihave Ho : O $$ [HW Hb Htail]
  · unfold O; iunfold backend.obsInX
    isplitl [HW]; · iexact HW
    isplitl [Hb]; · iexact Hb
    iexact Htail
  icases Hsaved with (#Hret | ⟨%hpd, %hok⟩)
  · imodintro
    isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
    ileft; isplitl
    · iapply Hreclose
      iframe Hcr Hlast Hrest
      iapply Hclose $$ %s; ileft; iframe Hix Hf Hslot
    ileft; iexact Hret
  iunfold restLinkAt at Hrest
  icases Hrest with ⟨%e, %he, #Hmeta, Hil⟩
  have ok : commitOk {s with eff := e} mi := ⟨Int.le_trans he hok.1, hok.2⟩
  icases il_commitI γr k0 γ.ph.ls {s with eff := e} mi hpd ok v
    $$ [$Hraft $Hpr $Hil] with ⟨Hpr, Hil, %B, #HB, %hf⟩
  iunfold ilLk at Hil
  icases Hil with ⟨%n, Hn, %hbound, #Hrows, #Hreach⟩
  ihave Hil : ilLk (GF := GF) γr k0 γ.ph.ls {s with eff := e} $$ [Hn]
  · iunfold ilLk; iexists n; iframe Hn Hrows Hreach; ipureintro; exact hbound
  iunfold ilReach at Hreach
  icases Hreach with ⟨%D, #HD, %hp⟩
  change uint.Z s.p = uint.Z γr.raft.ai0 + D.length at hp
  ihave %heq := srvRLogLb_eq_of_len γr A D (by omega) $$ [$HA $HD]
  subst D
  ihave #HrowsM := Hmeta
  iunfold batchMetaRows at HrowsM
  ihave %hmeta := HrowsM $$ %B %A HB HD
  have hmBD := hmeta (by rw [← hf.1]; exact hok.1)
    (by have := hok.2; have := hf.1; omega) (Int.le_of_eq hp.symm)
  have hi : uint.Z nm.ai0 + B.length = uint.Z mi := by
    have hh : γr.raft.ai0 = nm.ai0 := congrArg ServerRaftNames.ai0 hbase
    rw [hf.1, hh]
  ihave #HB' : srvRLogLb (GF := GF) (lateRN γr.raft.raft nm) B $$ []
  · rw [← hbase]; iexact HB
  icases ixLinkAt_model γr.raft.raft nm s B (by rw [hi]; exact hok)
    (by rintro j (h | ⟨h, _⟩); exact h.2; simp [hpd] at h)
    $$ [$Hix $HB'] with ⟨%pd, Hst, Hback⟩
  imod SnapshotRow.read Hp Hr E ht hk hm kv γm γr on nm.γs d ρ (batchLockInv γ TM) S X _
      (1 : Qp).half.half.half (kvModel nm.γk B) pd (crevOf γr.kv A)
      $$ [Hkv Hst Ho Hcr] with ⟨Hst, Hcr, Ho, Hresult⟩
  · iframe Hkv Htimer Hst Ho Hcr
  ihave Hix := Hback $$ Hst
  ihave Hjoined : iprop(O ∗ C ∗ lpSlotN γr.raft.raft nm γ.ph s ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S)) $$ [Ho HC Hslot Hresult]
  · icases Hresult with (#Hret | ⟨%hf', %u, #Himg⟩)
    · iframe Ho HC Hslot; ileft; iexact Hret
    ihave Hactive : crActive (GF := GF) γr k0 v S mi s.p $$ []
    · iunfold crActive; iexists B, A, u
      isimp only [hkv, ← hmBD.1] at Himg
      rw [hkv, ← hmBD.1] at hf'
      iframe HB HD Himg; ipureintro; exact ⟨hf.1, Or.inl hf.2, hp, hmBD.1, hmBD.2, hf'⟩
    let U := heldAt (GF := GF) γ (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1)
    let V := fun m => iprop(Q m ∗ U m)
    have heq := savedObs_wire γr.raft.raft.cl r γ d Ir Q U S X
    have htr := obs_rtMeta γr.raft.raft.cl r γ γ.ph d.γB d.P hP (mvccW d.gx) Ir V S X
    ihave Ho := heq.1 $$ Ho
    icases htr.1 $$ Ho with ⟨Ho, #Hd⟩
    icases obsInX_hkSavedRows_slot γr k0 γ γ.ph d hP Ir V S X v s mi w nm hbase hkv hpd hz hi0
      $$ [$Ho $HC $Hactive $Hslot] with ⟨Ho, HC, Hslot, Hrows⟩
    isplitl [Ho]
    · iapply heq.2; iapply htr.2 $$ [$Ho $Hd]
    iframe HC Hslot; iright; iexact Hrows
  icases Hjoined with ⟨Ho, HC, Hslot, Hresult⟩
  imodintro
  isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
  ileft
  isplitr [Hresult]
  · iapply Hreclose
    iframe Hcr Hlast
    isplitr [Hil]
    · iapply Hclose $$ %s; ileft; iframe Hix Hf Hslot
    iunfold restLinkAt; iexists e; iframe Hil Hmeta; ipureintro; exact he
  iright; iexact Hresult

/-! ### 3. Timeless 3-phase lifecycle guard and `w := some lw` restart wiring -/

/-- I-B, I-L. **Timeless 3-phase lifecycle guard** for the restarted boot backend:
1. **Pre-swap (`dghostVar π.wr 1 false`)**: carries `ghostVar π.mt (1/4) π.m0.1` (for
   `obsInX_preSwap_metaIdx_eq`) and `dghostVar γA.bt (1/2) false` (excluding `bootEnded γA`).
2. **Post-swap, pre-publish (`ghostVar γA.cur q π`)**: carries `dghostVar lw (1/8) none`
   (excluding `latePub lw nm` and selecting `consLk`'s left arm).
3. **Post-publish, unretired (`ghostVar γA.cur q π`)**: carries `latePub lw nm ∗ ghostVar nm.γlend (1/4) false`
   (split from `lendHalf lw false` on publication and reclaimed at retirement before `crSwap`,
   refuting `lentAt nm s` during `SnapshotRow.readSavedI`).

All disjuncts are `Timeless`, so `wireKB` stays directly compatible with `writer_payload_access`. -/
def restartWireGuard (γA : ApplyNames) (π : ApplyPhys) (lw : GName) (q : Qp) : IProp GF :=
  iprop(
    (dghostVar π.wr (DFrac.own 1) false ∗
      ghostVar π.mt (1 : Qp).half.half π.m0.1 ∗
      dghostVar γA.bt (DFrac.own (1 : Qp).half) false) ∨
    (ghostVar γA.cur q π ∗
      (dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∨
        ∃ nm : SrvLate, latePub lw nm ∗ ghostVar nm.γlend (1 : Qp).half.half false)))

instance restartWireGuard_timeless (γA : ApplyNames) (π : ApplyPhys) (lw : GName) (q : Qp) :
    Timeless (restartWireGuard (GF := GF) γA π lw q) := by
  unfold restartWireGuard latePub; infer_instance

/-- I-L. **Direct hook-retirement elimination for `restartWireGuard`** (preserves
the exact arm of `restartWireGuard`). -/
theorem restartWireGuard_hook (γA : ApplyNames) (π : ApplyPhys) (lw : GName)
    (Rw : TRow GF) (Lk : TLink GF) (TM : MetaCI → IProp GF) (H : IProp GF)
    (F : CoPset) (hF : ↑applyN ⊆ F) (q : Qp) :
    inv applyN (consInv (GF := GF) (γA.withPh π) Rw Lk) ∗
      restartWireGuard γA π lw q ∗
      batchLockInv (γA.withPh π) TM ∗
      (H ∨ applyRetired (γA.withPh π)) ⊢
    |={F}=> restartWireGuard γA π lw q ∗ batchLockInv (γA.withPh π) TM ∗ H := by
  iintro ⟨#Hinv, HG, Hb, Hh⟩
  iunfold restartWireGuard at HG
  icases HG with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, Hst⟩)
  · icases Hh with (HH | #Hr)
    · imodintro; iframe Hb HH; iunfold restartWireGuard; ileft; iframe Hwr Hmt Hbt
    iunfold batchLockInv at Hb
    icases Hb with ⟨%mm, Hml, -⟩
    iinv Hinv with Hi Hclose
    imod Hi with Hi
    iunfold consInv at Hi
    icases Hi with ⟨%πc, %l, %s, %mi, %w, -, -, Hrest, -⟩
    iunfold consRest at Hrest
    icases Hrest with ⟨Ha, Hret, -, Hbr⟩
    iunfold bootRest at Hbr
    icases Hbr with ⟨-, %nd, -, -, Hdead, -⟩
    icases writer_retired_suffix (γA.withPh π) πc l nd (ciEff ((γA.withPh π).withPh πc) s.k) mm.1
      $$ [$Hr $Hml $Ha $Hret $Hdead] with ⟨%hmem, -, -, Hret, -⟩
    have hm : π ∈ l := List.mem_of_mem_drop hmem
    iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc hm) $$ Hret with ⟨⟨%mr, -, -, #Hdone, -⟩, -⟩
    icases dghostVar_agree π.wr false _ true _ $$ Hwr Hdone with %he
    exact absurd he (by decide)
  · imod writer_mirror_hook (γA.withPh π) π rfl Rw Lk TM H F hF q $$ Hinv Hcur Hb Hh
      with ⟨Hcur, Hb, HH⟩
    imodintro; iframe Hb HH; iunfold restartWireGuard; iright; iframe Hcur Hst

/-- I-L. **Published-arm observer helper**: given `□ restartPublished (some lw) γr bk ρ γs` and
`restartWireGuard γA π lw q`, opens `consInv` at `crLink`, refutes the pre-swap and pre-publish
arms of `restartWireGuard`, calls `SnapshotRow.readSavedI` (preserving `srvPrI`), refutes
`lentAt nm s` using `ghostVar nm.γlend (1/4) false`, eliminates `applyRetired` via
`restartWireGuard_hook`, and returns `srvRetired ρ ∨ hkSavedRows γr k0 S` at mask
`(⊤ \ ↑bk.γB.db.ns) \ ↑cmtN` with zero later credits. -/
theorem restartPublished_obsInX_hkSavedRows
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ : GName) (γs : KVSNames)
    (lw γil : GName) (q : Qp) (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hc : γr.raft = ⟨c.γ, [], W64 0⟩)
    (S : Data) (X : VData)
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    let E := (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN
    □ restartPublished (some lw) γr bk ρ γs ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
      srvRaftLogInv γr.raft ∗
      restartWireGuard γA π lw q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ⊢
    |={E}=>
      restartWireGuard γA π lw q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro U Pkh E
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  have hApp : (↑applyN : CoPset) ⊆ E :=
    top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide)
  have ht : (↑SnapshotRow.timerN : CoPset) ⊆ E ∖ ↑applyN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "server_backend_timer" (by decide) (by decide) p hp
    have hd : (↑SnapshotRow.timerN : CoPset) ## ↑applyN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  have hk : (↑kvsN : CoPset) ⊆ (E ∖ ↑applyN) ∖ ↑SnapshotRow.timerN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "server_kv_store" (by decide) (by decide) p hp
    have hd1 : (↑kvsN : CoPset) ## ↑applyN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑kvsN : CoPset) ## ↑SnapshotRow.timerN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨h1,
      fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩
  have hm : (↑mvccN : CoPset) ⊆ ((E ∖ ↑applyN) ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "mvcc" (by decide) (by decide) p hp
    have hd1 : (↑mvccN : CoPset) ## ↑applyN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑mvccN : CoPset) ## ↑SnapshotRow.timerN := ndot_ne_disjoint nroot (by decide)
    have hd3 : (↑mvccN : CoPset) ## ↑kvsN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨
      Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd1 p ⟨hp, e⟩⟩,
      fun e => hd2 p ⟨hp, e⟩⟩, fun e => hd3 p ⟨hp, e⟩⟩
  iintro ⟨#HpubW, #Hinv, #Hraft, HG, Ho, Hpr⟩
  iunfold restartPublished at HpubW
  icases HpubW with ⟨%lw', %nm, %kv, %γm, %heq, #Hpub, #Hkv, #Htimer⟩
  obtain ⟨hlw, hγs, hkv, hpre, hai0⟩ := heq
  have hlw' : lw' = lw := Option.some_inj.mp hlw.symm
  subst lw'; subst hγs
  have hbase : γr.raft = lateRN γr.raft.raft nm := by
    cases h : γr.raft
    simp only [h, lateRN] at hpre hai0 ⊢
    congr 1
    · exact hpre.symm
    · exact hai0.symm
  imod inv_acc hApp $$ Hinv with ⟨>Hci, Hclose⟩
  iunfold consInv at Hci
  icases Hci with ⟨%πc, %l, %s, %mi, %w, HcurC, HC, Hrest, #HRw, HL⟩
  iunfold restartWireGuard at HG
  icases HG with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (Hlw | ⟨%nm', #Hpub', Hlend⟩)⟩)
  · -- Pre-swap arm: `Hpub : latePub lw nm` forces `consLk` right (`bootEnded γA`), contradicting `Hbt`
    iunfold consLk at HL
    icases HL with (⟨HB, -, -⟩ | ⟨#Hbe, -⟩)
    · isimp only [crLink, writerLink, writeLink, revisionLink, srvLink] at HB
      icases HB with ⟨HlwB, -⟩
      iunfold latePub at Hpub
      icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ HlwB Hpub with %hcon
      exact absurd hcon (by intro h; cases h)
    · iunfold bootEnded at Hbe
      icases dghostVar_agree γA.bt false _ true _ $$ Hbt Hbe with %hcon
      exact absurd hcon (by decide)
  · -- Post-swap pre-publish arm: `Hlw : dghostVar lw (1/8) none` contradicts `Hpub : latePub lw nm`
    iunfold latePub at Hpub
    icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hpub with %hcon
    exact absurd hcon (by intro h; cases h)
  · -- Post-swap published unretired arm: `nm' = nm`, `πc = π`, drive `SnapshotRow.readSavedI`!
    ihave #Hpub0 : latePub (GF := GF) lw nm $$ []; · iexact Hpub
    iunfold latePub at Hpub Hpub'
    icases dghostVar_agree lw (some nm) _ (some nm') _ $$ Hpub Hpub' with %hnm
    have hnm' : nm = nm' := Option.some_inj.mp hnm
    subst nm'
    icases ghostVar_agree γA.cur _ _ _ _ $$ Hcur HcurC with %hπc
    subst πc
    have hHo : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X =
        backend.obsInX bk.γB bk.P (mvccW bk.gx)
          (batchLockInv (γA.withPh π) (fun mm => iprop(rtMeta γr.raft.raft.cl tag' (γA.withPh π).ph bk.γB bk.P Ir Q mm ∗
            heldAt (γA.withPh π) (batchWrites lw (γA.withPh π).ph.q (γA.withPh π).ph.m0.1)
              (savedWrites lw (γA.withPh π).ph.q (γA.withPh π).ph.m0.1) mm.1))) S X := by
      simp only [Pkh, U, ApplyNames.withPh, hcl]
    ihave Ho' : backend.obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (fun mm => iprop(rtMeta γr.raft.raft.cl tag' (γA.withPh π).ph bk.γB bk.P Ir Q mm ∗
          heldAt (γA.withPh π) (batchWrites lw (γA.withPh π).ph.q (γA.withPh π).ph.m0.1)
            (savedWrites lw (γA.withPh π).ph.q (γA.withPh π).ph.m0.1) mm.1))) S X $$ [Ho]
    · rw [← hHo]; iexact Ho
    imod SnapshotRow.readSavedI Hp Hr (E ∖ ↑applyN) ht hk hm kv γm γr false nm hbase hkv
        bk ρ (γA.withPh π) tag' Ir Q hP S X s mi w lw γil k0 hz hi0
        $$ [$Hkv $Htimer $Hraft $Hpub0 $HL $HC $Hpr $Ho'] with ⟨⟨HC, Hpr, Ho'⟩, Hout⟩
    icases Hout with (⟨HL, Hres⟩ | ⟨Hlent, -⟩)
    rotate_left
    · -- Refute `lentAt nm s` via `Hlend : ghostVar nm.γlend (1/4) false`
      iunfold lentAt at Hlent
      icases Hlent with ⟨-, Hlt⟩
      icases ghostVar_agree nm.γlend _ _ _ _ $$ Hlend Hlt with %hcon
      exact absurd hcon (by decide)
    -- Close `applyN`
    imod Hclose $$ [HcurC HC Hrest HL] with -
    · inext; iunfold consInv; iexists π, l, s, mi, w
      iframe HcurC HC Hrest HRw HL
    ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X $$ [Ho']
    · rw [hHo]; iexact Ho'
    ihave HG : restartWireGuard γA π lw q $$ [Hcur Hlend]
    · iunfold restartWireGuard; iright; iframe Hcur; iright; iexists nm; iframe Hpub0 Hlend
    icases Hres with (#HretA | Hres)
    · -- Eliminate `applyRetired (γA.withPh π)` via `restartWireGuard_hook` (`Hcur : ghostVar γA.cur q π`)
      iunfold obsInX at Ho
      icases Ho with ⟨HW, Hb, Htail⟩
      ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv (crLink γr lw k0 γil)) $$ []
      · iExactEq Hinv; rfl
      imod restartWireGuard_hook γA π lw TRow.triv (crLink γr lw k0 γil) _ iprop(False) E hApp q
          $$ [$Hinv' $HG $Hb] with ⟨-, -, Hfalse⟩
      · iright; iexact HretA
      iexfalso; iexact Hfalse
    · imodintro; iframe HG Ho Hpr Hres

/-! ### 4. Unified `restartWireInv` (carries `dghostVar lw (1/4) none` alongside `restartPrePubBody`) -/

/-- I-B, I-L. **Unified `w := some lw` restart observer invariant**: identical to
`restartPrePubInv ... (some lw)` except that the pre-publication arm carries `dghostVar lw (1/4) none`
(split from `NewServer`'s `HlwK : dghostVar lw (1/2) none` and returned at `crPublish`). This makes
`restartPrePubBody` and `latePub lw nm` mutually exclusive without storing non-timeless handles in
`cmtInvLastR`'s `KB` payload. -/
def restartWireInv (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (lw : GName) : IProp GF :=
  inv restartPrePubN iprop(
    (dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      restartPrePubBody γr π bk ρ γst γs D A0) ∨
    (dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      □ restartPublished (some lw) γr bk ρ γs))

instance restartWireInv_persistent (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (lw : GName) :
    Persistent (restartWireInv (GF := GF) γr π bk ρ γst γs D A0 lw) := by
  unfold restartWireInv; infer_instance

/-- Allocate `restartWireInv` in Stage 0 with `w := some lw` and `dghostVar lw (1/4) none`. -/
theorem restartWireInv_alloc (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (lw : GName) (E : CoPset) :
    mvcc.preNewImageWit (GF := GF) bk D ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half.half) (kvClaim γr.kv A0) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ={E}=∗
    ∃ γst : GName,
      restartWireInv γr π bk ρ γst γs D A0 lw ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) := by
  iintro ⟨Hpre, Hck, Hlw⟩
  imod dghostVar_alloc (GF := GF) (none : PrePubPhase) with ⟨%γst, Hst⟩
  icases dghostVar_halves γst (none : PrePubPhase) $$ Hst with ⟨Hst1, Hst2⟩
  imod inv_alloc restartPrePubN E iprop(
    (dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      restartPrePubBody γr π bk ρ γst γs D A0) ∨
    (dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      □ restartPublished (some lw) γr bk ρ γs))
    $$ [Hlw Hst1 Hpre Hck] with #Hi
  · inext; ileft; iframe Hlw; iunfold restartPrePubBody; ileft; iframe Hst1 Hpre Hck
  imodintro; iexists γst; iunfold restartWireInv; iframe Hi Hst2

/-- Stage 0 -> Stage 1 `mvcc.api.newStoreHandoff` for `restartWireInv` (zero later credits). -/
theorem restartWireInv_handoff (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (lw : GName) :
    restartWireInv (GF := GF) γr π bk ρ γst γs D A0 lw ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ⊢
    mvcc.api.newStoreHandoff bk D (kvModel γr.kv A0) (crevOf γr.kv A0) (⊤ \ ↑restartPrePubN)
      (fun γm r_t => dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase)) := by
  iintro ⟨#Hi, Hst⟩
  iunfold mvcc.api.newStoreHandoff
  iunfold restartWireInv at Hi
  imod inv_acc (E := ⊤) (N := restartPrePubN) (by exact CoPset.subseteq_top) $$ Hi with ⟨HB, Hclose⟩
  icases HB with (⟨>Hlw, HB⟩ | ⟨>Hst', -⟩)
  rotate_left
  · iexfalso; icases dghostVar_agree γst (none : PrePubPhase) _ (some none) _ $$ Hst Hst' with %h
    exact absurd h (by intro h; cases h)
  iunfold restartPrePubBody at HB
  icases HB with (⟨>Hst', >Hpre, >Hck⟩ | H1 | ⟨>Hst', -⟩)
  · imodintro
    isplitl [Hpre]; · iexact Hpre
    iintro %γm %r_t ⟨#Hread, Hlive, HmvSt⟩
    imod dghostVar_update_halves (some (some (γm, r_t)) : PrePubPhase) γst (none : PrePubPhase) (none : PrePubPhase)
      $$ Hst Hst' with ⟨Hst, Hst'⟩
    imod Hclose $$ [Hlw Hst' Hlive HmvSt Hck] with -
    · inext; ileft; iframe Hlw; iunfold restartPrePubBody; iright; ileft
      iexists γm, r_t; iframe Hst' Hread Hlive HmvSt Hck
    imodintro; iexact Hst
  · ihave H1 : ▷ (∃ γm' r_t', dghostVar γst (DFrac.own (1 : Qp).half)
        (some (some (γm', r_t')) : PrePubPhase)) $$ [H1]
    · inext; icases H1 with ⟨%γm', %r_t', Hst1, -⟩; iexists γm', r_t'; iexact Hst1
    icases H1 with >H1
    icases H1 with ⟨%γm', %r_t', Hst1⟩
    iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hst1; cases h
  · iexfalso; icases dghostVar_agree γst (none : PrePubPhase) _ (some none) _
      $$ Hst Hst' with %h; exact absurd h (by intro h; cases h)

/-- Stage 1 -> Stage 2 (`kvStoreInv` + `□ SnapshotRow.timer`) transition for `restartWireInv`. -/
theorem restartWireInv_to_kvs (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel) (lw : GName)
    (kv : GoInterface) (γm : MvccName) (Pk : IProp GF) (r_t g_t : GName)
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A0)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A0)) :
    restartWireInv (GF := GF) γr π bk ρ γst γs D A0 lw ∗
      £ 1 ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (some (some (γm, r_t)) : PrePubPhase) ∗
      isMvcc (GF := GF) kv γm ∗
      newServerStoreFreshA γs ∗
      srvRLogLb γr.raft A0 ∗
      (⌜crevOf γr.kv A0 = -1⌝ ∨ kvCmpPermit γr.kv (crevOf γr.kv A0)) ∗
      ⧖ (mvcc.logCh (kvModel γr.kv A0)) ∗
      □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗
          TimerSlot.live r_t -∗ TimerSlot.observing γm bk g_t ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) ={⊤}=∗
    dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      kvStoreInv kv γm γr false γs ∗
      □ SnapshotRow.timer γm bk ρ ∗
      ghostVar γs.st (1 : Qp).half.half (kvModel γr.kv A0, (none : Option (List mvcc.Change))) ∗
      crOwn γs (crevOf γr.kv A0) ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗
          srvRetired ρ -∗ TimerSlot.observing γm bk g_t ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage bk) Pk) := by
  haveI := Hp.1 kv γm
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  iintro ⟨#Hi, Hlc, Hst, #Hmv, Hf, #Hlb, #Hcp, #Hrc, #Hret⟩
  iunfold restartWireInv at Hi
  imod inv_acc (E := ⊤) (N := restartPrePubN) (by exact CoPset.subseteq_top) $$ Hi with ⟨HB, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc HB with HB
  icases HB with (⟨Hlw, HB⟩ | ⟨Hst', -⟩)
  rotate_left
  · iexfalso; icases dghostVar_agree γst (some (some (γm, r_t)) : PrePubPhase) _ (some none) _
      $$ Hst Hst' with %h; exact absurd h (by intro h; cases h)
  iunfold restartPrePubBody at HB
  icases HB with (⟨Hst', -⟩ | ⟨%γm', %r_t', Hst', #Hread, Hlive, HmvSt, Hck⟩ | ⟨Hst', -⟩)
  · iexfalso; icases dghostVar_agree γst (some (some (γm, r_t)) : PrePubPhase) _ none _
      $$ Hst Hst' with %h; exact absurd h (by intro h; cases h)
  · icases dghostVar_agree γst (some (some (γm, r_t)) : PrePubPhase) _ (some (some (γm', r_t'))) _
      $$ Hst Hst' with %h
    have heq : γm = γm' ∧ r_t = r_t' := by cases h; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := heq
    imod restartPending_to_snapshotRow Hp (⊤ \ ↑restartPrePubN) kv γm γr γs bk Pk ρ r_t g_t A0
      (crevOf γr.kv A0) h0 hk $$ [$Hmv $HmvSt $Hf $Hlb $Hcp $Hrc $Hlive $Hread $Hret]
      with ⟨#HkvS, #Htm, Hw, Hcr, HretOut⟩
    imod dghostVar_update_halves (some none : PrePubPhase) γst _ _ $$ Hst Hst' with ⟨Hst, Hst'⟩
    iunfold wSt at Hw; iunfold wStQ at Hw
    icases Hw with ⟨HstVar, HcrVar⟩
    ihave ⟨HstA, HstB⟩ := (ghostVar_split_half γs.st (1 : Qp).half _).1 $$ HstVar
    imod Hclose $$ [Hlw Hst' HstB HcrVar Hck] with -
    · inext; ileft; iframe Hlw; iunfold restartPrePubBody; iright; iright
      iframe Hst'; iexists kv, γm; iframe HkvS Htm HstB HcrVar Hck
    imodintro
    iframe Hst HkvS Htm HstA Hcr HretOut
  · iexfalso; icases dghostVar_agree γst (some (some (γm, r_t)) : PrePubPhase) _ (some none) _
      $$ Hst Hst' with %h; exact absurd h (by intro h; cases h)

/-- Stage 2 -> Published (`crPublishAtQ`) transition for `restartWireInv`: recombines the
invariant's `dghostVar lw (1/4) none` with the caller's `dghostVar lw (1/4) none` into
`dghostVar lw (1/2) none` for `crPublishAtQ`, transitions `restartWireInv` to `restartPublished (some lw)`,
and returns the split `lendHalf` shares (`1/4` for the apply thread, `1/4` for `restartWireGuard`)
along with the remaining log, revision, and claim shares. -/
theorem restartWireInv_crPublish (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (γA : ApplyNames) (bk : mvcc.KBReal) (ρ γst : GName)
    (γs : KVSNames) (D : backend.Data) (A : List EntryModel) (lw : GName)
    (q : Qp) (Rw : TRow GF) (k0 : Nat) (γi : GName) (s : ApplyState)
    (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    restartWireInv γr γA.ph bk ρ γst γs D A lw ∗ £ 1 ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      inv applyN (consInv γA Rw (crLink γr lw k0 γi)) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      srvRLogLb γr.raft A ∗ lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ crOwn γs (crevOf γr.kv A)
      ={⊤}=∗ □ restartPublished (some lw) γr bk ρ γs ∗
        (∃ nm : SrvLate, latePub lw nm ∗
          ghostVar nm.γlend (1 : Qp).half.half false ∗
          ghostVar nm.γlend (1 : Qp).half.half false) ∗
        unbumpWit lw ∗ dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s ∗
        ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∗
        wStQ γs (1 : Qp).half.half.half (kvModel γr.kv A) (crevOf γr.kv A) ∗
        dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim γr.kv A) := by
  have hE : (↑applyN : CoPset) ⊆ ⊤ ∖ ↑restartPrePubN := by
    have hd : (↑applyN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => hd p ⟨hp, h⟩⟩
  iintro ⟨#Hi, Hlc, Hst, #Hinv, HlwC, Hk, Ht, #He, #HA, Hl, Hcr⟩
  iunfold restartWireInv at Hi
  imod inv_acc (E := ⊤) (N := restartPrePubN) (by exact CoPset.subseteq_top) $$ Hi with ⟨HB, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc HB with HB
  icases HB with (⟨HlwI, HB⟩ | ⟨Hst', #Hpub⟩)
  rotate_left
  · iunfold restartPublished at Hpub
    icases Hpub with ⟨%lw', %nm, %kv, %γm, %heq, #Hpub', -⟩
    have hlw' : lw' = lw := Option.some_inj.mp heq.1.symm
    subst lw'
    iunfold latePub at Hpub'
    icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ HlwC Hpub' with %hcon
    exact absurd hcon (by intro h; cases h)
  iunfold restartPrePubBody at HB
  icases HB with (⟨Hst', -⟩ | ⟨%γm', %r_t', Hst', -⟩ | ⟨Hst', %kv, %γm, HkvS, #Htm, HstG, HcrG, Hck⟩)
  · iexfalso; icases dghostVar_agree γst (some none : PrePubPhase) _ none _ $$ Hst Hst' with %h
    exact absurd h (by intro h; cases h)
  · iexfalso; icases dghostVar_agree γst (some none : PrePubPhase) _ (some (some (γm', r_t'))) _
      $$ Hst Hst' with %h; exact absurd h (by intro h; cases h)
  haveI := Hp.1 kv γm
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  ihave #HkvP : kvStoreInv kv γm γr false γs $$ [HkvS]; · iexact HkvS
  -- Combine `dghostVar lw (1/4) none + (1/4) none = (1/2) none`
  icombine HlwC HlwI as HlwHalf
  ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half γs.st (1 : Qp).half.half _).1 $$ HstG
  icases dghostVar_split γA.ph.ck (kvClaim γr.kv A) (DFrac.own lpQ) (DFrac.own lpQ)
      $$ [Hck] with ⟨Hc1, Hc2⟩
  · rw [DFrac.op_own, lpQ, Qp.half_add_half]; iexact Hck
  imod crPublishAtQ _ hE γA q Rw lw γr k0 γi γs s A none h0 he hA
      $$ [$Hinv $HlwHalf $Hk $Ht $He $Hs1 $HA $Hc1 $Hl $Hcr] with ⟨%nm, #Hpub, %hn, Hout⟩
  ihave #HpubW : □ restartPublished (some lw) γr bk ρ γs $$ []
  · iintro !>; iunfold restartPublished; iexists lw, nm, kv, γm
    iframe Hpub HkvP Htm; ipureintro; exact ⟨rfl, hn⟩
  imod Hclose $$ [Hst'] with -
  · inext; iright; iframe Hst' HpubW
  icases Hout with ⟨Hlend, Hu, Hinst, Ht, Hrev⟩
  iunfold lendHalf at Hlend
  icases Hlend with ⟨%nm', #Hpub', Hlf⟩
  iunfold latePub at Hpub Hpub'
  icases dghostVar_agree lw (some nm) _ (some nm') _ $$ Hpub Hpub' with %hnm
  have hnm' : nm = nm' := Option.some_inj.mp hnm
  subst nm'
  ihave ⟨Hlf1, Hlf2⟩ := (ghostVar_split_half nm.γlend (1 : Qp).half false).1 $$ Hlf
  imodintro
  iframe HpubW Hu Hinst Ht Hrev Hc2
  isplitl [Hlf1 Hlf2]
  · iexists nm; iunfold latePub; iframe Hpub Hlf1 Hlf2
  iunfold wStQ; iframe Hs2 HcrG

/-- Branch BEFORE needing `metaIdx S = metaIdx D`, consuming one later credit `£ 1`. -/
theorem restartWireInv_access (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (ρ γst : GName) (γs : KVSNames) (D : backend.Data) (A0 : List EntryModel)
    (lw : GName) (E : CoPset) (hE : ↑restartPrePubN ⊆ E) :
    restartWireInv (GF := GF) γr π bk ρ γst γs D A0 lw ∗ £ 1 ⊢
      |={E, E ∖ ↑restartPrePubN}=>
        (dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
          restartPrePubBody γr π bk ρ γst γs D A0 ∗
          (▷ (dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
              restartPrePubBody γr π bk ρ γst γs D A0) ={E ∖ ↑restartPrePubN, E}=∗ True)) ∨
        (□ restartPublished (some lw) γr bk ρ γs ∗ (|={E ∖ ↑restartPrePubN, E}=> True)) := by
  iintro ⟨#Hi, Hlc⟩
  iunfold restartWireInv at Hi
  imod inv_acc hE $$ Hi with ⟨HB, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc HB with HB
  imodintro
  icases HB with (⟨Hlw, HB⟩ | ⟨Hdone, #Hpub⟩)
  · ileft; iframe Hlw HB
    iintro HB
    iapply Hclose; inext; ileft; iexact HB
  · iright; iframe Hpub
    iapply Hclose; inext; iright; iframe Hdone Hpub

/-- I-B, I-L. **Unified `w := some lw` restart observer over `restartWireInv`**:
1. Uses Option B's single `£ 1` in `restartWireInv_access` to branch BEFORE needing `metaIdx S = metaIdx D`.
2. On the startup arm: derives `metaIdx S = metaIdx D` from `obsInX` + `π.mt` (pre-swap via
   `obsInX_preSwap_metaIdx_eq`; post-swap pre-pub via `obsInX_postSwap_prePub_metaIdx_eq`, never
   from `Pr` on the raw map), frames out `Ir`/`Q`/`heldAt`, and calls `restartPrePubBody_obsInX_hkSavedRows`.
3. On the published arm: closes `restartPrePubN` immediately and calls `restartPublished_obsInX_hkSavedRows`
   (driving `SnapshotRow.readSavedI` over `crLink`). -/
theorem restartWireInv_obsInX_hkSavedRows
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName) (γs : KVSNames)
    (lw γil : GName) (q : Qp) (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D S : Data) (X : VData)
    (hm : metaIs D π.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    let E := (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN
    restartWireInv γr π bk ρ γst γs D A0 lw ∗
      (£ 1 : IProp GF) ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      srvRaftLogInv γr.raft ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      restartWireGuard γA π lw q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ⊢
    |={E}=>
      restartWireGuard γA π lw q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro U Pkh E
  have hpreN : (↑restartPrePubN : CoPset) ⊆ E :=
    top_ns_in_cmt_mask_wire bk path hns "server_restart_prepub" (by decide) (by decide)
  have hApp : (↑applyN : CoPset) ⊆ E ∖ ↑restartPrePubN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide) p hp
    have hd : (↑applyN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  iintro ⟨#Hi, Hlc, #HcertD, #HA0, #Hraft, #Hinv, #Hil, HG, Ho, Hpr⟩
  imod restartWireInv_access γr π bk ρ γst γs D A0 lw E hpreN $$ [$Hi $Hlc]
    with (⟨Hlw, HB, Hclose⟩ | ⟨#Hpub, Hclose⟩)
  · -- Startup arm: frame `U`, `Ir`, `Q` out of `Pkh`, derive `metaIdx S = metaIdx D` from mirror
    have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
    let V := fun m => iprop(Q m ∗ U m)
    have hso : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ⊣⊢
        obsInX bk.γB bk.P (mvccW bk.gx)
          (batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P Ir V)) S X := by
      have hs := savedObs_wire c.cl tag' (γA.withPh π) bk Ir Q U S X
      simpa [Pkh, U, V, ApplyNames.withPh] using hs
    have hfr := obsInX_rtMeta_frame c.cl tag' γA π bk.γB bk.P hP (mvccW bk.gx) Ir V S X
    ihave HoV := hso.1 $$ Ho
    icases hfr.1 $$ HoV with ⟨Ho0, HIr, HV⟩
    -- Derive `metaIdx S = metaIdx D` from `obsInX` + `π.mt` (pre-swap or post-swap pre-pub)
    iunfold restartWireGuard at HG
    icases HG with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (HlwG | ⟨%nm, #Hpub, -⟩)⟩)
    · -- Pre-swap: `ghostVar π.mt (1/4) π.m0.1`
      icases obsInX_preSwap_rtMeta_metaIdx_eq c.cl tag' γA π bk hP iprop(True) (fun _ => iprop(True))
          D S X (1 : Qp).half.half hm $$ [$Ho0 $Hmt] with ⟨Ho0, Hmt, %hmi⟩
      ihave Hclose' : iprop(▷ restartPrePubBody γr π bk ρ γst γs D A0 ={E ∖ ↑restartPrePubN, E}=∗ True)
          $$ [Hlw Hclose]
      · iintro HB'; iapply Hclose; inext; iframe Hlw HB'
      imod restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
          hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
          $$ [$HB $Hclose' $HcertD $HA0 $Hil $Ho0] with ⟨Ho0, Hres⟩
      imodintro
      iframe Hpr Hres
      isplitl [Hwr Hmt Hbt]
      · iunfold restartWireGuard; ileft; iframe Hwr Hmt Hbt
      · iapply hso.2; iapply hfr.2; iframe Ho0 HIr HV
    · -- Post-swap pre-pub: open `consInv`, use `Hlw : dghostVar lw (1/4) none` to force `s.p = π.m0.1`
      imod obsInX_postSwap_prePub_metaIdx_eq c.cl tag' γA π π rfl rfl rfl bk hP
          iprop(True) (fun _ => iprop(True)) TRow.triv γr lw k0 γil D S X q (1 : Qp).half.half hm
          (E ∖ ↑restartPrePubN) hApp $$ [$Hinv $Hcur $Hlw $Ho0] with ⟨Hcur, Hlw, Ho0, %hmi⟩
      ihave Hclose' : iprop(▷ restartPrePubBody γr π bk ρ γst γs D A0 ={E ∖ ↑restartPrePubN, E}=∗ True)
          $$ [Hlw Hclose]
      · iintro HB'; iapply Hclose; inext; iframe Hlw HB'
      imod restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
          hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
          $$ [$HB $Hclose' $HcertD $HA0 $Hil $Ho0] with ⟨Ho0, Hres⟩
      imodintro
      iframe Hpr Hres
      isplitl [Hcur HlwG]
      · iunfold restartWireGuard; iright; iframe Hcur; ileft; iexact HlwG
      · iapply hso.2; iapply hfr.2; iframe Ho0 HIr HV
    · -- Impossible: `Hpub : latePub lw nm` contradicts `Hlw : dghostVar lw (1/4) none`
      iunfold latePub at Hpub
      icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hpub with %hcon
      exact absurd hcon (by intro h; cases h)
  · -- Published arm: close `restartPrePubN` IMMEDIATELY and drive `SnapshotRow.readSavedI`!
    imod Hclose with -
    iapply restartPublished_obsInX_hkSavedRows Hp Hr c γr k0 tag' γA π bk ρ γs lw γil q Ir Q
      path hns hP hc S X hi0
    iframe Hpub Hinv Hraft HG Ho Hpr

/-- I-B, I-L. **Direct `RestartInterval2Linked.restartPrePubInv_access` observer at `w := some lw`**:
uses unmodified `RestartInterval2Linked.restartPrePubInv` (`_access` at `w := some lw` and Option B's
`£ 1`, branching BEFORE needing `metaIdx S = metaIdx D`). On the startup arm, takes the caller's
pre-pub `lw = none` exclusion witness (`□ (restartPrePubBody ... -∗ dghostVar lw ... none)` is
avoided by passing `restartWireGuard` on the pre-swap/pre-pub arms and handling a published
`restartWireGuard` directly if `□ restartPublished` is also available; here we state the exact
pre-pub/published split directly over `restartPrePubInv ... (some lw)`). -/
theorem restartPrePubInv_obs_wired_lc
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst : GName) (γs : KVSNames)
    (lw γil : GName) (q : Qp) (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D S : Data) (X : VData)
    (hm : metaIs D π.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    let E := (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN
    let G := iprop(
      (dghostVar π.wr (DFrac.own 1) false ∗
        ghostVar π.mt (1 : Qp).half.half π.m0.1 ∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false) ∨
      (ghostVar γA.cur q π ∗
        (dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∨
          (□ restartPublished (some lw) γr bk ρ γs ∗
            ∃ nm : SrvLate, latePub lw nm ∗ ghostVar nm.γlend (1 : Qp).half.half false))))
    restartPrePubInv γr π bk ρ γst γs D A0 (some lw) ∗
      (£ 1 : IProp GF) ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      srvRaftLogInv γr.raft ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      G ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ⊢
    |={E}=>
      G ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro U Pkh E G
  have hpreN : (↑restartPrePubN : CoPset) ⊆ E :=
    top_ns_in_cmt_mask_wire bk path hns "server_restart_prepub" (by decide) (by decide)
  have hApp : (↑applyN : CoPset) ⊆ E ∖ ↑restartPrePubN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide) p hp
    have hd : (↑applyN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  let V := fun m => iprop(Q m ∗ U m)
  have hso : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ⊣⊢
      obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P Ir V)) S X := by
    have hs := savedObs_wire c.cl tag' (γA.withPh π) bk Ir Q U S X
    simpa [Pkh, U, V, ApplyNames.withPh] using hs
  have hfr := obsInX_rtMeta_frame c.cl tag' γA π bk.γB bk.P hP (mvccW bk.gx) Ir V S X
  iintro ⟨#Hi, Hlc, #HcertD, #HA0, #Hraft, #Hinv, #Hil, HG, Ho, Hpr⟩
  imod restartPrePubInv_access γr π bk ρ γst γs D A0 (some lw) E hpreN $$ [$Hi $Hlc]
    with (⟨HB, Hclose⟩ | ⟨Hpub, Hclose⟩)
  · -- Startup arm of `RestartInterval2Linked.restartPrePubInv_access`
    unfold G
    icases HG with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (Hlw | ⟨#Hpub, %nm, #Hlp, Hlend⟩)⟩)
    · ihave HoV := hso.1 $$ Ho
      icases hfr.1 $$ HoV with ⟨Ho0, HIr, HV⟩
      icases obsInX_preSwap_rtMeta_metaIdx_eq c.cl tag' γA π bk hP iprop(True) (fun _ => iprop(True))
          D S X (1 : Qp).half.half hm $$ [$Ho0 $Hmt] with ⟨Ho0, Hmt, %hmi⟩
      imod restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
          hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
          $$ [$HB $Hclose $HcertD $HA0 $Hil $Ho0] with ⟨Ho0, Hres⟩
      imodintro; iframe Hpr Hres
      isplitl [Hwr Hmt Hbt]; · ileft; iframe Hwr Hmt Hbt
      iapply hso.2; iapply hfr.2; iframe Ho0 HIr HV
    · ihave HoV := hso.1 $$ Ho
      icases hfr.1 $$ HoV with ⟨Ho0, HIr, HV⟩
      imod obsInX_postSwap_prePub_metaIdx_eq c.cl tag' γA π π rfl rfl rfl bk hP
          iprop(True) (fun _ => iprop(True)) TRow.triv γr lw k0 γil D S X q (1 : Qp).half.half hm
          (E ∖ ↑restartPrePubN) hApp $$ [$Hinv $Hcur $Hlw $Ho0] with ⟨Hcur, Hlw, Ho0, %hmi⟩
      imod restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
          hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
          $$ [$HB $Hclose $HcertD $HA0 $Hil $Ho0] with ⟨Ho0, Hres⟩
      imodintro; iframe Hpr Hres
      isplitl [Hcur Hlw]; · iright; iframe Hcur; ileft; iexact Hlw
      iapply hso.2; iapply hfr.2; iframe Ho0 HIr HV
    · -- Already have `□ restartPublished (some lw)`: close `restartPrePubN` and run published reader
      imod Hclose $$ [HB] with -
      · inext; iexact HB
      ihave HGw : restartWireGuard γA π lw q $$ [Hcur Hlend]
      · iunfold restartWireGuard; iright; iframe Hcur; iright; iexists nm; iframe Hlp Hlend
      imod restartPublished_obsInX_hkSavedRows Hp Hr c γr k0 tag' γA π bk ρ γs lw γil q Ir Q
          path hns hP hc S X hi0 $$ [$Hpub $Hinv $Hraft $HGw $Ho $Hpr] with ⟨HGw, Ho, Hpr, Hres⟩
      imodintro; iframe Ho Hpr Hres
      iunfold restartWireGuard at HGw
      icases HGw with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (Hlw | ⟨%nm', #Hlp', Hlend⟩)⟩)
      · ileft; iframe Hwr Hmt Hbt
      · iright; iframe Hcur; iright; iframe Hpub
        iunfold latePub at Hlp
        icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hlp with %hcon
        exact absurd hcon (by intro h; cases h)
      · iright; iframe Hcur; iright; iframe Hpub; iexists nm'; iframe Hlp' Hlend
  · -- Published or retired arm of `RestartInterval2Linked.restartPrePubInv_access`: close immediately!
    imod Hclose with -
    icases Hpub with (#Hpub | #Hret)
    · unfold G
      icases HG with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (Hlw | ⟨-, %nm, #Hlp, Hlend⟩)⟩)
      · ihave HGw : restartWireGuard γA π lw q $$ [Hwr Hmt Hbt]
        · iunfold restartWireGuard; ileft; iframe Hwr Hmt Hbt
        imod restartPublished_obsInX_hkSavedRows Hp Hr c γr k0 tag' γA π bk ρ γs lw γil q Ir Q
            path hns hP hc S X hi0 $$ [$Hpub $Hinv $Hraft $HGw $Ho $Hpr] with ⟨HGw, Ho, Hpr, Hres⟩
        imodintro; iframe Ho Hpr Hres
        iunfold restartWireGuard at HGw
        icases HGw with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (Hlw | ⟨%nm, #Hlp, Hlend⟩)⟩)
        · ileft; iframe Hwr Hmt Hbt
        · iright; iframe Hcur; iright; iframe Hpub
          iunfold restartPublished at Hpub
          icases Hpub with ⟨%lw', %nm, %kv, %γm, %heq, #Hlp, -⟩
          have hlw' : lw' = lw := Option.some_inj.mp heq.1.symm
          subst lw'; iunfold latePub at Hlp
          icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hlp with %hcon
          exact absurd hcon (by intro h; cases h)
        · iright; iframe Hcur; iright; iframe Hpub; iexists nm; iframe Hlp Hlend
      · iunfold restartPublished at Hpub
        icases Hpub with ⟨%lw', %nm, %kv, %γm, %heq, #Hlp, -⟩
        have hlw' : lw' = lw := Option.some_inj.mp heq.1.symm
        subst lw'; iunfold latePub at Hlp
        icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hlp with %hcon
        exact absurd hcon (by intro h; cases h)
      · ihave HGw : restartWireGuard γA π lw q $$ [Hcur Hlend]
        · iunfold restartWireGuard; iright; iframe Hcur; iright; iexists nm; iframe Hlp Hlend
        imod restartPublished_obsInX_hkSavedRows Hp Hr c γr k0 tag' γA π bk ρ γs lw γil q Ir Q
            path hns hP hc S X hi0 $$ [$Hpub $Hinv $Hraft $HGw $Ho $Hpr] with ⟨HGw, Ho, Hpr, Hres⟩
        imodintro; iframe Ho Hpr Hres
        iunfold restartWireGuard at HGw
        icases HGw with (⟨Hwr, Hmt, Hbt⟩ | ⟨Hcur, (Hlw | ⟨%nm', #Hlp', Hlend⟩)⟩)
        · ileft; iframe Hwr Hmt Hbt
        · iunfold latePub at Hlp
          icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hlp with %hcon
          exact absurd hcon (by intro h; cases h)
        · iright; iframe Hcur; iright; iframe Hpub; iexists nm'; iframe Hlp' Hlend
    · imodintro; iframe HG Ho Hpr; ileft; iexact Hret

/-! ### 5. Real Option B `cmtLastLawRLC` producer (`wireKB` + `restartCommitLaw_wired_lc`) -/

/-- I-B, I-L. Timeless backend commit payload for the wired restart path. -/
def wireKB (c : DataNU) (γc γb ρ : GName) (tag : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (lw : GName) (q : Qp) (Dl Dn : Data) : IProp GF :=
  iprop(srvRetired ρ ∨ restartWireGuard γA π lw q ∗ kbStageB c γc γb tag Dl Dn)

instance wireKB_timeless (c : DataNU) (γc γb ρ : GName) (tag : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (lw : GName) (q : Qp) (Dl Dn : Data) :
    Timeless (wireKB (GF := GF) c γc γb ρ tag γA π lw q Dl Dn) := by
  unfold wireKB; infer_instance

/-- I-B, I-L, I-F. **Concrete restart `cmtLastLawRLC` producer (Option B, `w := some lw`)**:
combines `restartWireInv_obsInX_hkSavedRows`, `restartWireGuard_hook`, `obsInX_floorLast`,
`hkSavedRows_image`, `srvHk_conf`, and `commit35_step` to discharge the real Option B
`cmtLastLawRLC` at `Pkh` (`rtMeta ... ∗ heldAt ... (batchWrites ...) (savedWrites ...)`),
`srvPrI`, `wireKB` (`Timeless`), `openSeedHkI`, and `savedLast` across all 4 restart phases
(Interval 1/2A pre-New, Interval 2B pending-writer across `u = true` `compactLockfree`, Interval 3
post-New pre-publish, and post-publish live `crLink`). -/
theorem restartCommitLaw_wired_lc
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γc γb ρ : GName) (tag : Option Nat)
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (bk : mvcc.KBReal)
    (γst : GName) (γs : KVSNames) (lw γil : GName) (q : Qp)
    (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D : Data)
    (hm : metaIs D π0.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let π := futPhys π0 bk.γB
    let tag' := openTag tag (uint.nat (metaIdx D))
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    restartWireInv γr π bk ρ γst γs D A0 lw ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      srvRaftLogInv γr.raft ∗
      bootClosed γb ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ⊢
    cmtLastLawRLC bk.γB bk.P (mvccW bk.gx) Pkh (srvPrI γr k0 π0.ls)
      (wireKB c γc γb ρ tag γA π lw q)
      (openSeedHkI γr k0 γA π0 bk.P bk.γB)
      (savedLast π0.q (uint.nat (metaIdx D))) := by
  intro π tag' U Pkh
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  have hmiD : uint.nat π0.m0.1 = uint.nat (metaIdx D) := by rw [metaIdx_of_metaIs hm]
  have hmπ : metaIs D π.m0 := hm
  have hApp : (↑applyN : CoPset) ⊆ (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN :=
    top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide)
  unfold cmtLastLawRLC
  iintro ⟨#Hwi, #HcertD, #HA0, #HL, #Hcl, #Hinv⟩ !> %Dl %Dn %S %X Hlc HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast, %hb⟩
  let V := fun m => iprop(Q m ∗ U m)
  have hso : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ⊣⊢
      obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P Ir V)) S X := by
    have hs := savedObs_wire c.cl tag' (γA.withPh π) bk Ir Q U S X
    simpa [Pkh, U, V, ApplyNames.withPh] using hs
  have hrt := obs_rtMeta c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir V S X
  ihave HoV := hso.1 $$ Ho
  icases hrt.1 $$ HoV with ⟨HoM, #Hds⟩
  icases obsInX_floorLast c.cl γA π bk.γB bk.P hP (mvccW bk.gx) Ir V Dn S X $$ [HoM Hlast]
    with ⟨⟨%hle, #Hnew⟩, HoM, -⟩
  · iframe HoM Hlast
  have hs : uint.nat (metaIdx D) ≤ uint.nat (metaIdx S) := Nat.le_trans hb hle
  ihave Hnext : savedLast π0.q (uint.nat (metaIdx D)) S $$ []
  · iunfold savedLast; iframe Hnew; ipureintro; exact hs
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X $$ [HoM]
  · iapply hso.2; iapply hrt.2; iframe HoM Hds
  iunfold wireKB at HK
  icases HK with (#Hret | ⟨HG, HK⟩)
  · imodintro; iframe Hnext Ho Hpr; iunfold wireKB; ileft; iexact Hret
  -- Resolve `openSeedHkI` (`ilCertI ∨ applyRetired`) via `restartWireGuard_hook`
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  iunfold openSeedHkI at Hhook
  ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv (crLink γr lw k0 γil)) $$ []
  · iExactEq Hinv; rfl
  imod restartWireGuard_hook γA π lw TRow.triv (crLink γr lw k0 γil) _
      (ilCertI γr k0 (uint.nat π0.m0.1) (rbData bk.P S) (bkImage.metaIdxOf S))
      _ hApp q $$ [$Hinv' $HG $Hb $Hhook] with ⟨HG, Hb, #Hil⟩
  ihave #Hil' : ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) $$ []
  · rw [← hmiD]; iExactEq Hil; rfl
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X $$ [Hw Hb Hrest]
  · iunfold obsInX; iframe Hw Hb Hrest
  -- Derive `hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S` from `#Hil`
  ihave %hi0 : ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝ $$ []
  · by_cases h0S : uint.nat (metaIdx S) = 0
    · ihave %hr0 := openSeedHkI_zero_restImgI γr k0 γA π0 bk bk.γB S hz h0S $$ Hil
      ipureintro; intro _; exact hr0
    · ipureintro; intro h; exact absurd h h0S
  imod restartWireInv_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs lw γil q Ir Q
      path hns hP hbp hclaim hc hpin A0 D S X hmπ hA0len hDclm hStOk hi0
      $$ [$Hwi $Hlc $HcertD $HA0 $HL $Hinv $Hil' $HG $Ho $Hpr] with ⟨HG, Ho, Hpr, Hres⟩
  icases Hres with (#Hret | Hrows)
  · imodintro; iframe Hnext Ho Hpr; iunfold wireKB; ileft; iexact Hret
  · ihave #Hhk : srvHk γr k0 (uint.nat (metaIdx D)) bk.P S $$ []
    · iunfold srvHk; iapply ilCertI_to_ilCert; iExactEq Hil'; rfl
    ihave #Himg := hkSavedRows_image (GF := GF) c.γ γr k0 (uint.nat (metaIdx D)) bk.P S hp hc hpin
        $$ [$HL $Hhk $Hrows]
    imod srvHk_conf γr k0 (uint.nat (metaIdx D)) bk.P S hp hpin.1 bk.γB path hns $$ [$HL $Hhk] with Hconf
    ihave #Hcert : dbCertS c.γ tag' S $$ [Hconf]
    · iunfold dbCertS
      iframe Himg Hds
      have hcl' : γr.raft.raft.cl = c.γ.cl := by rw [hc]
      rw [← hcl']; iexact Hconf
    imod commit35_step c γc γb tag (uint.nat (metaIdx D)) Dl Dn S hb hle $$ Hcl HK Hcert with HK
    imodintro
    iframe Hnext Ho Hpr
    iunfold wireKB; iright; iframe HG HK

/-! ### 6. Timeless `restartLendInv` and real `restartPendingKB` Option B `cmtLastLawRLC` producer -/

abbrev restartLendN : Namespace := nroot .@ "server_restart_lend"

/-- I-B, I-L. **100% `Timeless` post-publication lend invariant** (0 later credits to open):
* Arm 1 (`srvRetired ρ ∗ token γret`): generation retired (unused `ρ0` during recovery, or
  post-publication retirement before `crSwap`).
* Arm 2 (`dghostVar lw (1/8) none`): pre-publication (directly refuted by `latePub lw nm` once
  `restartPrePubInv` enters `□ restartPublished (some lw)`).
* Arm 3 (`bootEnded γA ∗ latePub lw nm ∗ ghostVar nm.γlend (1/4) false`): post-publication unretired;
  feeds `SnapshotRow.readSavedI` on commits and hands back `ghostVar nm.γlend (1/4) false` at
  retirement before `crSwap` with 0 later credits. -/
def restartLendInv (γA : ApplyNames) (ρ γret lw : GName) : IProp GF :=
  inv restartLendN iprop(
    (srvRetired ρ ∗ token γret) ∨
    dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∨
    ∃ nm : SrvLate, bootEnded γA ∗ latePub lw nm ∗
      ghostVar nm.γlend (1 : Qp).half.half false)

instance restartLendInv_persistent (γA : ApplyNames) (ρ γret lw : GName) :
    Persistent (restartLendInv (GF := GF) γA ρ γret lw) := by
  unfold restartLendInv; infer_instance

/-- Allocate `restartLendInv` in Arm 2 (pre-publication), depositing `dghostVar lw (1/8) none`. -/
theorem restartLendInv_alloc (γA : ApplyNames) (ρ lw : GName) (E : CoPset) :
    dghostVar (GF := GF) lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ={E}=∗
    ∃ γret : GName,
      restartLendInv γA ρ γret lw ∗
      token γret := by
  iintro Hlw
  imod token_alloc (GF := GF) with ⟨%γret, Hret⟩
  imod inv_alloc restartLendN E iprop(
      (srvRetired ρ ∗ token γret) ∨
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∨
      ∃ nm : SrvLate, bootEnded γA ∗ latePub lw nm ∗
        ghostVar nm.γlend (1 : Qp).half.half false)
    $$ [Hlw] with #Hi
  · inext; iright; ileft; iexact Hlw
  imodintro
  iexists γret
  iunfold restartLendInv
  iframe Hi Hret

/-- Retire an unused pre-publication `restartLendInv` (e.g., `ρ0` on recovery arm `bmJ`),
reclaiming `dghostVar lw (1/8) none` with 0 later credits. -/
theorem restartLendInv_retire_prePub (γA : ApplyNames) (ρ γret lw : GName)
    (E : CoPset) (hE : ↑restartLendN ⊆ E) :
    restartLendInv (GF := GF) γA ρ γret lw ∗
      token γret ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
      srvRetired ρ ={E}=∗
    dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
    dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) := by
  iintro ⟨#Hi, Htok, HlwC, #Hret⟩
  iunfold restartLendInv at Hi
  imod inv_acc hE $$ Hi with ⟨HB, Hclose⟩
  imod HB with HB
  icases HB with (⟨-, Htok'⟩ | HlwI | ⟨%nm, -, #Hlp, -⟩)
  · iexfalso; iapply token_exclusive γret $$ Htok Htok'
  · imod Hclose $$ [Htok] with -
    · inext; ileft; iframe Hret Htok
    imodintro; iframe HlwC HlwI
  · iunfold latePub at Hlp
    icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ HlwC Hlp with %hcon
    exact absurd hcon (by intro h; cases h)

/-- **Combined `crPublish` step** over `RestartInterval2Linked.restartPrePubInv ... (some lw)` and
`restartLendInv`: takes the caller's `dghostVar lw (1/8) none` (recombining `1/4` from
`restartPrePubInv` + `1/8` from `restartLendInv` + `1/8` from caller = `1/2` for `crPublishAtQ`),
atomically publishes the writer link, moves `restartPrePubInv` to `□ restartPublished (some lw)`,
moves `restartLendInv` to Arm 3, and hands the apply thread
`token γret ∗ ghostVar nm.γlend (1/4) false` (ready for `restartLendInv_retire_postPub` before `crSwap`). -/
theorem restartPrePubLend_crPublish (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (γA : ApplyNames) (bk : mvcc.KBReal) (ρ γst γret : GName)
    (γs : KVSNames) (D : backend.Data) (A : List EntryModel) (lw : GName)
    (q : Qp) (Rw : TRow GF) (k0 : Nat) (γi : GName) (s : ApplyState)
    (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    restartPrePubInv γr γA.ph bk ρ γst γs D A (some lw) ∗
      restartLendInv γA ρ γret lw ∗
      £ 1 ∗
      dghostVar γst (DFrac.own (1 : Qp).half) (some none : PrePubPhase) ∗
      token γret ∗
      inv applyN (consInv γA Rw (crLink γr lw k0 γi)) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      srvRLogLb γr.raft A ∗ lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ crOwn γs (crevOf γr.kv A)
      ={⊤}=∗
    ∃ nm : SrvLate,
      latePub lw nm ∗
      □ restartPublished (some lw) γr bk ρ γs ∗
      token γret ∗
      ghostVar nm.γlend (1 : Qp).half.half false ∗
      unbumpWit lw ∗ dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s ∗
      ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∗
      wStQ γs (1 : Qp).half.half.half (kvModel γr.kv A) (crevOf γr.kv A) ∗
      dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim γr.kv A) := by
  have hE_lend : (↑restartLendN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  have hE_pre : (↑restartPrePubN : CoPset) ⊆ ⊤ ∖ ↑restartLendN := by
    have hd : (↑restartPrePubN : CoPset) ## ↑restartLendN := ndot_ne_disjoint nroot (by decide)
    intro p hp; exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => hd p ⟨hp, h⟩⟩
  have hE_app : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑restartLendN) ∖ ↑restartPrePubN := by
    have hd1 : (↑applyN : CoPset) ## ↑restartLendN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑applyN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun h => hd1 p ⟨hp, h⟩⟩, fun h => hd2 p ⟨hp, h⟩⟩
  iintro ⟨#Hi, #Hli, Hlc, Hst, Htok, #Hinv, Hw8, Hk, Ht, #He, #HA, Hl, Hcr⟩
  -- Open `restartLendInv` (0 later credits, timeless) to obtain its `1/8` of `lw = none`
  iunfold restartLendInv at Hli
  imod inv_acc hE_lend $$ Hli with ⟨HLB, HcloseL⟩
  imod HLB with HLB
  icases HLB with (⟨-, Htok'⟩ | Hw8i | ⟨%nm0, -, #Hlp0, -⟩)
  · iexfalso; iapply token_exclusive γret $$ Htok Htok'
  · -- Combine caller's `1/8` + `restartLendInv`'s `1/8` = `1/4` of `lw = none`
    icombine Hw8 Hw8i as Hw4
    -- Open `restartPrePubInv` with `£ 1`
    iunfold restartPrePubInv at Hi
    imod inv_acc hE_pre $$ Hi with ⟨HPB, HcloseP⟩
    imod lc_fupd_elim_later $$ Hlc HPB with HPB
    icases HPB with (⟨HPB, Hlw4⟩ | ⟨-, #Hdone⟩ | ⟨Hfull, -⟩)
    · iunfold restartPrePubBody at HPB
      icases HPB with (⟨H0, -⟩ | ⟨%γm, %r, H1, -⟩ | ⟨H2, %kv, %γm, Hkv, #Htm, Hs, HcrB, Hck⟩)
      · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst H0; cases h
      · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst H1; cases h
      haveI := Hp.1 kv γm
      haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
        rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
      ihave #Hkv := Hkv
      iunfold restartPrePubLw at Hlw4
      icombine Hw4 Hlw4 as Hw2
      ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half γs.st (1 : Qp).half.half _).1 $$ Hs
      icases dghostVar_split γA.ph.ck (kvClaim γr.kv A) (DFrac.own lpQ) (DFrac.own lpQ)
          $$ [Hck] with ⟨Hc1, Hc2⟩
      · rw [DFrac.op_own, lpQ, Qp.half_add_half]; iexact Hck
      imod crPublishAtQ _ hE_app γA q Rw lw γr k0 γi γs s A none h0 he hA
          $$ [$Hinv $Hw2 $Hk $Ht $He $Hs1 $HA $Hc1 $Hl $Hcr] with ⟨%nm, #Hp, %hn, Hlend, Hu, Hinst, Ht, Hrev⟩
      iunfold lendHalf at Hlend
      icases Hlend with ⟨%nm', #Hp', Hgl⟩
      iunfold latePub at Hp Hp'
      icases dghostVar_agree lw (some nm) _ (some nm') _ $$ Hp Hp' with %hnm
      have hnm' : nm' = nm := (Option.some.inj hnm).symm
      subst nm'
      ihave ⟨Hgl1, Hgl2⟩ := (ghostVar_split_half nm.γlend (1 : Qp).half false).1 $$ Hgl
      ihave #Hlp : latePub lw nm $$ []
      · iunfold latePub; iexact Hp
      ihave #Hdone : iprop(□ restartPublished (some lw) γr bk ρ γs) $$ []
      · iintro !>; iunfold restartPublished
        iexists lw, nm, kv, γm; iframe Hlp Hkv Htm
        ipureintro; exact ⟨rfl, hn⟩
      imod HcloseP $$ [H2] with -
      · inext; iright; ileft; iframe H2 Hdone
      imod HcloseL $$ [Hgl1] with -
      · inext; iright; iright; iexists nm; iframe He Hlp Hgl1
      imodintro; iexists nm
      iframe Hlp Hdone Htok Hgl2 Hu Hinst Ht Hrev Hc2
      iunfold wStQ; iframe Hs2 HcrB
    · iunfold restartPublished at Hdone
      icases Hdone with ⟨%w, %nm, %kv, %γm, %h, #Hlate, -⟩
      have hw := Option.some.inj h.1
      subst w
      iunfold latePub at Hlate
      icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hw4 Hlate with %hcon
      exact absurd hcon (by intro h; cases h)
    · iexfalso; ihave %h := dghostVar_agree γst _ _ _ _ $$ Hst Hfull; cases h
  · iunfold latePub at Hlp0
    icases dghostVar_agree lw (none : Option SrvLate) _ (some nm0) _ $$ Hw8 Hlp0 with %hcon
    exact absurd hcon (by intro h; cases h)

/-- **Zero-credit post-publication retirement before `crSwap`**: once `selectedRestartWriterB_sync`
retires `ρ` (yielding `#Hret : srvRetired ρ`), trades `token γret ∗ srvRetired ρ ∗ latePub lw nm`
for `ghostVar nm.γlend (1/4) false`, which recombines with the apply thread's own `1/4` into full
`lendHalf lw false` for `crSwap`. -/
theorem restartLendInv_retire_postPub (γA : ApplyNames) (ρ γret lw : GName) (nm : SrvLate)
    (E : CoPset) (hE : ↑restartLendN ⊆ E) :
    restartLendInv (GF := GF) γA ρ γret lw ∗
      token γret ∗ srvRetired ρ ∗ latePub lw nm ={E}=∗
    ghostVar nm.γlend (1 : Qp).half.half false := by
  iintro ⟨#Hi, Htok, #Hret, #Hlp⟩
  iunfold restartLendInv at Hi
  imod inv_acc hE $$ Hi with ⟨HB, Hclose⟩
  imod HB with HB
  icases HB with (⟨-, Htok'⟩ | Hlw | ⟨%nm', -, #Hlp', Hgl⟩)
  · iexfalso; iapply token_exclusive γret $$ Htok Htok'
  · iunfold latePub at Hlp
    icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw Hlp with %hcon
    exact absurd hcon (by intro h; cases h)
  · iunfold latePub at Hlp Hlp'
    icases dghostVar_agree lw (some nm) _ (some nm') _ $$ Hlp Hlp' with %heq
    have hnm : nm' = nm := (Option.some.inj heq).symm
    subst nm'
    imod Hclose $$ [Htok] with -
    · inext; ileft; iframe Hret Htok
    imodintro; iexact Hgl

/-- Recombine `ghostVar nm.γlend (1/4) false` (returned by `restartLendInv_retire_postPub`)
with the apply thread's own `ghostVar nm.γlend (1/4) false` into `lendHalf lw false` for `crSwap`. -/
theorem lendHalf_of_quarters (lw : GName) (nm : SrvLate) :
    latePub (GF := GF) lw nm ∗
      ghostVar nm.γlend (1 : Qp).half.half false ∗
      ghostVar nm.γlend (1 : Qp).half.half false ⊢
    lendHalf lw false := by
  iintro ⟨#Hlp, H1, H2⟩
  iunfold lendHalf
  iexists nm; iframe Hlp
  iapply (ghostVar_split_half nm.γlend (1 : Qp).half false).2
  iframe H1 H2

/-- Resolve `openSeedHkI` (`H ∨ applyRetired`) using `restartPendingGuard`. -/
theorem restartPendingGuard_hook (γA : ApplyNames) (π : ApplyPhys) (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (H : IProp GF) (E : CoPset) (he : ↑applyN ⊆ E) (q : Qp) :
    inv applyN (consInv (GF := GF) (γA.withPh π) Rw Lk) ∗
      restartPendingGuard γA π q ∗ batchLockInv (γA.withPh π) TM ∗
      (H ∨ applyRetired (γA.withPh π)) ⊢
    |={E}=> restartPendingGuard γA π q ∗ batchLockInv (γA.withPh π) TM ∗ H := by
  iintro ⟨#Hi, HG, Hb, (HH | #Hret)⟩
  · imodintro; iframe HG Hb HH
  ihave HGp := restartPendingGuard_to_pendingGuard γA π q $$ HG
  iunfold pendingGuard at HGp
  imod (writer_pending_hook (γA.withPh π) Rw Lk TM iprop(False) E he q) $$ Hi HGp Hb []
      with ⟨-, -, Hfalse⟩
  · iright; iexact Hret
  iexfalso; iexact Hfalse

/-- Post-publication observer over `restartPublished (some lw)` at arbitrary mask `E` containing
`applyN`, `SnapshotRow.timerN`, `kvsN`, and `mvccN` (used inside `restartLendInv` open). -/
private theorem restartPublished_readSaved_E
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ : GName) (γs : KVSNames)
    (lw γil : GName) (q : Qp) (Ir : IProp GF) (Q : w64 → IProp GF)
    (hP : ciKeys bk.P) (hc : γr.raft = ⟨c.γ, [], W64 0⟩)
    (S : Data) (X : VData) (nm : SrvLate)
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S)
    (E : CoPset)
    (hApp : (↑applyN : CoPset) ⊆ E)
    (ht : (↑SnapshotRow.timerN : CoPset) ⊆ E ∖ ↑applyN)
    (hk : (↑kvsN : CoPset) ⊆ (E ∖ ↑applyN) ∖ ↑SnapshotRow.timerN)
    (hm : (↑mvccN : CoPset) ⊆ ((E ∖ ↑applyN) ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN) :
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    □ restartPublished (some lw) γr bk ρ γs ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
      srvRaftLogInv γr.raft ∗
      bootEnded γA ∗ latePub lw nm ∗ ghostVar nm.γlend (1 : Qp).half.half false ∗
      restartPendingGuard γA π q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ⊢
    |={E}=>
      ghostVar nm.γlend (1 : Qp).half.half false ∗
      restartPendingGuard γA π q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro U Pkh
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  iintro ⟨#HpubW, #Hinv, #Hraft, #Hbe, #Hlp, Hlend, HG, Ho, Hpr⟩
  iunfold restartPendingGuard at HG
  icases HG with (⟨Hwr, Hbt, Hmt⟩ | ⟨%πs, %hπs, Hcur⟩)
  · iunfold bootEnded at Hbe
    icases dghostVar_agree γA.bt false _ true _ $$ Hbt Hbe with %hcon
    exact absurd hcon (by decide)
  obtain ⟨hmt, hm0, hpend, hq, hck, hls, hwr, hrk0, hrs, hbP⟩ := hπs
  iunfold restartPublished at HpubW
  icases HpubW with ⟨%lw', %nm', %kv, %γm, %heq, #Hlp', #Hkv, #Htimer⟩
  obtain ⟨hlw, hγs, hkv, hpre, hai0⟩ := heq
  have hlw' : lw' = lw := Option.some_inj.mp hlw.symm
  subst lw'; subst hγs
  iunfold latePub at Hlp Hlp'
  icases dghostVar_agree lw (some nm) _ (some nm') _ $$ Hlp Hlp' with %hnm
  have hnm' : nm' = nm := (Option.some.inj hnm).symm
  subst nm'
  have hbase : γr.raft = lateRN γr.raft.raft nm := by
    cases h : γr.raft
    simp only [h, lateRN] at hpre hai0 ⊢
    congr 1
    · exact hpre.symm
    · exact hai0.symm
  -- First eliminate `applyRetired (γA.withPh π)` from `Ho`'s `heldAt` before opening `applyN`!
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Htail⟩
  ihave #Hinvπ : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv (crLink γr lw k0 γil)) $$ []
  · iExactEq Hinv; rfl
  -- Inspect `heldAt` inside `batchLockInv` (destructing `Hb` cleanly)
  isimp only [Pkh, U] at Hb
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm, HmtB, ⟨HrtB, HheldB⟩, HpendB, #HrfB, #HtermB⟩
  iunfold heldAt at HheldB
  icases HheldB with (HswB | ⟨HbwB, #Hretπ⟩)
  rotate_left
  · ihave HbTmp : batchLockInv (γA.withPh π) (fun _ => iprop(True)) $$ [HmtB HpendB]
    · iunfold batchLockInv; iexists mm; iframe HmtB HpendB HrfB HtermB
    imod writer_mirror_hook (γA.withPh π) πs hmt
        TRow.triv (crLink γr lw k0 γil) (fun _ => iprop(True)) iprop(False) E hApp q
        $$ Hinvπ Hcur HbTmp [] with ⟨-, -, Hfalse⟩
    · iright; iexact Hretπ
    iexfalso; iexact Hfalse
  imod inv_acc hApp $$ Hinv with ⟨>Hci, Hclose⟩
  iunfold consInv at Hci
  icases Hci with ⟨%πc, %l, %s, %mi, %w, HcurC, HC, Hrest, #HRw, HL⟩
  icases ghostVar_agree γA.cur _ _ _ _ $$ Hcur HcurC with %hπeq
  subst πc
  -- Obtain persistent `applyRegd (γA.withPh πs)` from `consRest` to transport `batchLockInv`
  iunfold consRest at Hrest
  icases Hrest with ⟨HregA, HretI, HfutI, HbootR⟩
  ihave #HlbReg := monoListLbOwn_get γA.reg 1 (l ++ [πs]) $$ HregA
  ihave #HregS : applyRegd (GF := GF) (γA.withPh πs) $$ []
  · iunfold applyRegd
    iexists l.length
    iapply monoListIdxOwn_get l.length πs (by simp) $$ HlbReg
  ihave Hrest : consRest (GF := GF) (γA.withPh πs) l (ciEff (γA.withPh πs) s.k) $$ [HregA HretI HfutI HbootR]
  · iunfold consRest; iframe HregA HretI HfutI HbootR
  ihave %hrsπ : ⌜π.rs = γA.ci.rs⌝ $$ []
  · iapply applyRegdF_rs (γA.withPh π) $$ HrfB
  ihave #HrfS : applyRegdF (GF := GF) (γA.withPh πs) $$ []
  · iunfold applyRegdF
    isplitr
    · ileft; iexact HregS
    ipureintro; exact hrs.trans hrsπ
  have hrtEq : ∀ mm', rtMeta (GF := GF) c.cl tag' π bk.γB bk.P Ir Q mm' =
      rtMeta γr.raft.raft.cl tag' πs bk.γB bk.P Ir Q mm' := by
    intro mm'; unfold rtMeta metaCk metaRkOk srvLockQ; simp only [hcl, hm0, hrk0, hq, hck, hrs]
  ihave HoS : backend.obsInX bk.γB bk.P (mvccW bk.gx)
      (batchLockInv (γA.withPh πs) (fun mm => iprop(rtMeta γr.raft.raft.cl tag' (γA.withPh πs).ph bk.γB bk.P Ir Q mm ∗
        heldAt (γA.withPh πs) (batchWrites lw (γA.withPh πs).ph.q (γA.withPh πs).ph.m0.1)
          (savedWrites lw (γA.withPh πs).ph.q (γA.withPh πs).ph.m0.1) mm.1))) S X
      $$ [Hw HmtB HrtB HswB HpendB Htail]
  · iunfold obsInX; iframe Hw Htail
    iunfold batchLockInv; iexists mm; iframe HrfS
    isplitl [HmtB]; · iExactEq HmtB; simp only [ApplyNames.mt, hmt]
    isplitl [HrtB HswB]
    · isplitl [HrtB]; · iExactEq HrtB; exact hrtEq mm
      iunfold heldAt; ileft; iExactEq HswB; simp only [hq, hm0]
    isplitl [HpendB]; · iExactEq HpendB; simp only [ApplyNames.pend, hpend]
    iExactEq HtermB; unfold wrDone; simp only [ApplyNames.m0, ApplyNames.wr, hm0, hwr]
  ihave HprS : srvPrI γr k0 (γA.withPh πs).ph.ls (rbData bk.P S) $$ [Hpr]
  · iExactEq Hpr; simp only [hls]
  ihave #HlpN : latePub (GF := GF) lw nm $$ []
  · iunfold latePub; iexact Hlp
  imod SnapshotRow.readSavedI Hp Hr (E ∖ ↑applyN) ht hk hm kv γm γr false nm hbase hkv
      bk ρ (γA.withPh πs) tag' Ir Q hP S X s mi w lw γil k0 hz hi0
      $$ [$Hkv $Htimer $Hraft $HlpN $HL $HC $HprS $HoS] with ⟨⟨HC, HprS, HoS⟩, Hout⟩
  icases Hout with (⟨HL, Hres⟩ | ⟨Hlent, -⟩)
  rotate_left
  · -- Refute `lentAt nm s` via `Hlend : ghostVar nm.γlend (1/4) false`
    iunfold lentAt at Hlent
    icases Hlent with ⟨-, Hlt⟩
    icases ghostVar_agree nm.γlend _ _ _ _ $$ Hlend Hlt with %hcon
    exact absurd hcon (by decide)
  -- Close `applyN`
  imod Hclose $$ [HcurC HC Hrest HL] with -
  · inext; iunfold consInv; iexists πs, l, s, mi, w
    iframe HcurC HC Hrest HRw HL
  -- Refute `applyRetired (γA.withPh πs)` in both `Hres` and `HoS`'s `heldAt` using `writer_selected_hook`!
  ihave #HinvS : inv applyN (consInv (GF := GF) (γA.withPh πs) TRow.triv (crLink γr lw k0 γil)) $$ []
  · iExactEq Hinv; rfl
  iunfold obsInX at HoS
  icases HoS with ⟨Hw, HbS, Htail⟩
  icases Hres with (#HretS | Hres)
  · imod writer_selected_hook (γA.withPh πs) TRow.triv (crLink γr lw k0 γil) _ iprop(False) E hApp q
        $$ HinvS Hcur HbS [] with ⟨-, -, Hfalse⟩
    · iright; iexact HretS
    iexfalso; iexact Hfalse
  iunfold batchLockInv at HbS
  icases HbS with ⟨%mm2, HmtB, ⟨HrtB, HheldB⟩, HpendB, #HrfS2, #HtermB2⟩
  iunfold heldAt at HheldB
  icases HheldB with (HswB | ⟨HbwB, #HretS⟩)
  rotate_left
  · ihave HbTmp : batchLockInv (γA.withPh πs) (fun _ => iprop(True)) $$ [HmtB HpendB]
    · iunfold batchLockInv; iexists mm2; iframe HmtB HpendB HrfS2 HtermB2
    imod writer_selected_hook (γA.withPh πs) TRow.triv (crLink γr lw k0 γil) (fun _ => iprop(True))
        iprop(False) E hApp q $$ HinvS Hcur HbTmp [] with ⟨-, -, Hfalse⟩
    · iright; iexact HretS
    iexfalso; iexact Hfalse
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X $$ [Hw HmtB HrtB HswB HpendB Htail]
  · iunfold obsInX; iframe Hw Htail
    unfold Pkh U; iunfold batchLockInv; iexists mm2; iframe HrfB
    isplitl [HmtB]; · iExactEq HmtB; simp only [ApplyNames.mt, hmt]
    isplitl [HrtB HswB]
    · isplitl [HrtB]; · iExactEq HrtB; exact (hrtEq mm2).symm
      iunfold heldAt; ileft; iExactEq HswB; simp only [hq, hm0]
    isplitl [HpendB]; · iExactEq HpendB; simp only [ApplyNames.pend, hpend]
    iExactEq HtermB2; unfold wrDone; simp only [ApplyNames.m0, ApplyNames.wr, hm0, hwr]
  ihave Hpr : srvPrI γr k0 π.ls (rbData bk.P S) $$ [HprS]
  · iExactEq HprS; simp only [hls]
  imodintro; iframe Hlend Ho Hpr Hres
  iunfold restartPendingGuard; iright; iexists πs; iframe Hcur
  ipureintro; exact ⟨hmt, hm0, hpend, hq, hck, hls, hwr, hrk0, hrs, hbP⟩

/-- I-B, I-L. **Unified observer over `RestartInterval2Linked.restartPrePubInv ... (some lw)` +
`restartLendInv` + `DataBornSelRt.restartPendingGuard`** using Option B's `£ 1`:
* Startup arm (`restartPrePubInv_accessLw` Arm 1): gives `restartPrePubBody ∗ dghostVar lw (1/4) none`;
  derives `metaIdx S = metaIdx D` from the mirror (`obsInX_preSwap_rtMeta_metaIdx_eq` or
  `obsInX_postSwap_prePub_metaIdx_eq`), then calls `restartPrePubBody_obsInX_hkSavedRows`.
* Retired-before-New arm (`restartPrePubInv_accessLw` Arm 3): returns `srvRetired ρ`.
* Published arm (`restartPrePubInv_accessLw` Arm 2, `□ restartPublished (some lw)`): closes
  `restartPrePubN`, opens `restartLendInv` (0 later credits, timeless), refutes Arm 2 via `latePub`
  vs `dghostVar lw (1/8) none`, returns `srvRetired ρ` on Arm 1, and runs `restartPublished_readSaved_E`
  (`SnapshotRow.readSavedI`) on Arm 3. -/
theorem restartPrePubLend_obsInX_hkSavedRows
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γr : ReadNames) (k0 : Nat) (tag tag' : Option Nat)
    (γA : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (ρ γst γret : GName) (γs : KVSNames)
    (lw γil : GName) (q : Qp) (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D S : Data) (X : VData)
    (hm : metaIs D π.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0))
    (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    let E := (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN
    restartPrePubInv γr π bk ρ γst γs D A0 (some lw) ∗
      restartLendInv γA ρ γret lw ∗
      (£ 1 : IProp GF) ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      srvRaftLogInv γr.raft ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ∗
      ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) ∗
      restartPendingGuard γA π q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ⊢
    |={E}=>
      restartPendingGuard γA π q ∗
      obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ∗
      srvPrI γr k0 π.ls (rbData bk.P S) ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S) := by
  intro U Pkh E
  have hpreN : (↑restartPrePubN : CoPset) ⊆ E :=
    top_ns_in_cmt_mask_wire bk path hns "server_restart_prepub" (by decide) (by decide)
  have hAppPre : (↑applyN : CoPset) ⊆ E ∖ ↑restartPrePubN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide) p hp
    have hd : (↑applyN : CoPset) ## ↑restartPrePubN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  have hLendN : (↑restartLendN : CoPset) ⊆ E :=
    top_ns_in_cmt_mask_wire bk path hns "server_restart_lend" (by decide) (by decide)
  have hAppL : (↑applyN : CoPset) ⊆ E ∖ ↑restartLendN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide) p hp
    have hd : (↑applyN : CoPset) ## ↑restartLendN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd p ⟨hp, e⟩⟩
  have htL : (↑SnapshotRow.timerN : CoPset) ⊆ (E ∖ ↑restartLendN) ∖ ↑applyN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "server_backend_timer" (by decide) (by decide) p hp
    have hd1 : (↑SnapshotRow.timerN : CoPset) ## ↑restartLendN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑SnapshotRow.timerN : CoPset) ## ↑applyN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨h1,
      fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩
  have hkL : (↑kvsN : CoPset) ⊆ ((E ∖ ↑restartLendN) ∖ ↑applyN) ∖ ↑SnapshotRow.timerN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "server_kv_store" (by decide) (by decide) p hp
    have hd1 : (↑kvsN : CoPset) ## ↑restartLendN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑kvsN : CoPset) ## ↑applyN := ndot_ne_disjoint nroot (by decide)
    have hd3 : (↑kvsN : CoPset) ## ↑SnapshotRow.timerN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨h1,
      fun e => hd1 p ⟨hp, e⟩⟩, fun e => hd2 p ⟨hp, e⟩⟩, fun e => hd3 p ⟨hp, e⟩⟩
  have hmL : (↑mvccN : CoPset) ⊆ (((E ∖ ↑restartLendN) ∖ ↑applyN) ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN := by
    intro p hp
    have h1 := top_ns_in_cmt_mask_wire bk path hns "mvcc" (by decide) (by decide) p hp
    have hd1 : (↑mvccN : CoPset) ## ↑restartLendN := ndot_ne_disjoint nroot (by decide)
    have hd2 : (↑mvccN : CoPset) ## ↑applyN := ndot_ne_disjoint nroot (by decide)
    have hd3 : (↑mvccN : CoPset) ## ↑SnapshotRow.timerN := ndot_ne_disjoint nroot (by decide)
    have hd4 : (↑mvccN : CoPset) ## ↑kvsN := ndot_ne_disjoint nroot (by decide)
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨
      Iris.Std.LawfulSet.mem_diff.2 ⟨h1, fun e => hd1 p ⟨hp, e⟩⟩,
      fun e => hd2 p ⟨hp, e⟩⟩, fun e => hd3 p ⟨hp, e⟩⟩, fun e => hd4 p ⟨hp, e⟩⟩
  let V := fun m => iprop(Q m ∗ U m)
  have hso : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ⊣⊢
      obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P Ir V)) S X := by
    have hs := savedObs_wire c.cl tag' (γA.withPh π) bk Ir Q U S X
    simpa [Pkh, U, V, ApplyNames.withPh] using hs
  have hfr := obsInX_rtMeta_frame c.cl tag' γA π bk.γB bk.P hP (mvccW bk.gx) Ir V S X
  iintro ⟨#Hi, #Hli, Hlc, #HcertD, #HA0, #Hraft, #Hinv, #Hil, HG, Ho, Hpr⟩
  imod restartPrePubInv_accessLw γr π bk ρ γst γs D A0 (some lw) E hpreN $$ [$Hi $Hlc]
    with (⟨HB, Hlw, Hclose⟩ | ⟨Hpub, Hclose⟩)
  · -- Startup arm: `Hlw : restartPrePubLw (some lw)` = `dghostVar lw (1/4) none`
    iunfold restartPendingGuard at HG
    icases HG with (⟨Hwr, Hbt, Hmt⟩ | ⟨%πs, %hπs, Hcur⟩)
    · ihave HoV := hso.1 $$ Ho
      icases hfr.1 $$ HoV with ⟨Ho0, HIr, HV⟩
      icases obsInX_preSwap_rtMeta_metaIdx_eq c.cl tag' γA π bk hP iprop(True) (fun _ => iprop(True))
          D S X (1 : Qp).half.half hm $$ [$Ho0 $Hmt] with ⟨Ho0, Hmt, %hmi⟩
      ihave Hclose' : iprop(▷ restartPrePubBody γr π bk ρ γst γs D A0 ={E ∖ ↑restartPrePubN, E}=∗ True)
          $$ [Hclose Hlw]
      · iintro Hbody; iapply Hclose; inext; iframe Hbody Hlw
      imod restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
          hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
          $$ [$HB $Hclose' $HcertD $HA0 $Hil $Ho0] with ⟨Ho0, Hres⟩
      imodintro; iframe Hpr Hres
      isplitl [Hwr Hbt Hmt]; · iunfold restartPendingGuard; ileft; iframe Hwr Hbt Hmt
      iapply hso.2; iapply hfr.2; iframe Ho0 HIr HV
    · obtain ⟨hmt, hm0, hpend, hq, hck, hls, hwr, hrk0, hrs, hbP⟩ := hπs
      ihave HoV := hso.1 $$ Ho
      icases hfr.1 $$ HoV with ⟨Ho0, HIr, HV⟩
      iunfold restartPrePubLw at Hlw
      imod obsInX_postSwap_prePub_metaIdx_eq c.cl tag' γA π πs hmt (congrArg Prod.fst hm0) hpend bk hP
          iprop(True) (fun _ => iprop(True)) TRow.triv γr lw k0 γil D S X q (1 : Qp).half.half hm
          (E ∖ ↑restartPrePubN) hAppPre $$ [$Hinv $Hcur $Hlw $Ho0] with ⟨Hcur, Hlw, Ho0, %hmi⟩
      ihave Hclose' : iprop(▷ restartPrePubBody γr π bk ρ γst γs D A0 ={E ∖ ↑restartPrePubN, E}=∗ True)
          $$ [Hclose Hlw]
      · iintro Hbody; iapply Hclose; inext; iframe Hbody; iunfold restartPrePubLw; iexact Hlw
      imod restartPrePubBody_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γs path hns
          hP hbp hclaim hc hpin A0 D S X hmi hA0len hDclm hStOk
          $$ [$HB $Hclose' $HcertD $HA0 $Hil $Ho0] with ⟨Ho0, Hres⟩
      imodintro; iframe Hpr Hres
      isplitl [Hcur]
      · iunfold restartPendingGuard; iright; iexists πs; iframe Hcur
        ipureintro; exact ⟨hmt, hm0, hpend, hq, hck, hls, hwr, hrk0, hrs, hbP⟩
      iapply hso.2; iapply hfr.2; iframe Ho0 HIr HV
  · -- Published or retired arm: close `restartPrePubN` immediately
    imod Hclose with -
    icases Hpub with (#Hpub | #Hret)
    · iunfold restartLendInv at Hli
      imod inv_acc hLendN $$ Hli with ⟨HLB, HcloseL⟩
      imod HLB with HLB
      icases HLB with (⟨#Hret, Htok⟩ | Hlw8 | ⟨%nm, #Hbe, #Hlp, Hgl⟩)
      · imod HcloseL $$ [Htok] with -
        · inext; ileft; iframe Hret Htok
        imodintro; iframe HG Ho Hpr; ileft; iexact Hret
      · iunfold restartPublished at Hpub
        icases Hpub with ⟨%lw', %nm, %kv, %γm, %heq, #Hlp, -⟩
        have hlw' : lw' = lw := Option.some_inj.mp heq.1.symm
        subst lw'; iunfold latePub at Hlp
        icases dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hlw8 Hlp with %hcon
        exact absurd hcon (by intro h; cases h)
      · imod restartPublished_readSaved_E Hp Hr c γr k0 tag' γA π bk ρ γs lw γil q Ir Q
            hP hc S X nm hi0 (E ∖ ↑restartLendN) hAppL htL hkL hmL
            $$ [$Hpub $Hinv $Hraft $Hbe $Hlp $Hgl $HG $Ho $Hpr] with ⟨Hgl, HG, Ho, Hpr, Hres⟩
        imod HcloseL $$ [Hgl] with -
        · inext; iright; iright; iexists nm; iframe Hbe Hlp Hgl
        imodintro; iframe HG Ho Hpr Hres
    · imodintro; iframe HG Ho Hpr; ileft; iexact Hret

/-- I-B, I-L, I-F. **Production restart `cmtLastLawRLC` producer over `DataBornSelRt.restartPendingKB`**
(Option B, `w := some lw`): plugs `RestartInterval2Linked.restartPrePubInv ... (some lw)` +
`restartLendInv` + `restartPendingGuard` directly into Option B's `cmtLastLawRLC` at `Pkh`
(`rtMeta ... ∗ heldAt ... (batchWrites ...) (savedWrites ...)`), `srvPrI`, `openSeedHkI`, and
`savedLast`. -/
theorem restartCommitLaw_rt_lc
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (c : DataNU) (γc γb ρ : GName) (tag : Option Nat)
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (bk : mvcc.KBReal)
    (γst γret : GName) (γs : KVSNames) (lw γil : GName) (q : Qp)
    (Ir : IProp GF) (Q : w64 → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hbp : mvcc.bridgeParams bk.P)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (hclaim : bk.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (A0 : List EntryModel) (D : Data)
    (hm : metaIs D π0.m0) (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP bk.P D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let π := futPhys π0 bk.γB
    let tag' := openTag tag (uint.nat (metaIdx D))
    let U := heldAt (GF := GF) (γA.withPh π)
      (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1)
    let Pkh := batchLockInv (γA.withPh π)
      (fun mm => iprop(rtMeta c.cl tag' π bk.γB bk.P Ir Q mm ∗ U mm.1))
    restartPrePubInv γr π bk ρ γst γs D A0 (some lw) ∗
      restartLendInv γA ρ γret lw ∗
      dbCertS c.γ tag D ∗
      srvRLogLb γr.raft A0 ∗
      srvRaftLogInv γr.raft ∗
      bootClosed γb ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γil)) ⊢
    cmtLastLawRLC bk.γB bk.P (mvccW bk.gx) Pkh (srvPrI γr k0 π0.ls)
      (restartPendingKB c γc γb ρ tag γA π q)
      (openSeedHkI γr k0 γA π0 bk.P bk.γB)
      (savedLast π0.q (uint.nat (metaIdx D))) := by
  intro π tag' U Pkh
  have hz : γr.raft.ai0 = W64 0 := by rw [hc]
  have hmiD : uint.nat π0.m0.1 = uint.nat (metaIdx D) := by rw [metaIdx_of_metaIs hm]
  have hmπ : metaIs D π.m0 := hm
  have hApp : (↑applyN : CoPset) ⊆ (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN :=
    top_ns_in_cmt_mask_wire bk path hns "apply" (by decide) (by decide)
  unfold cmtLastLawRLC
  iintro ⟨#Hpi, #Hli, #HcertD, #HA0, #HL, #Hcl, #Hinv⟩ !> %Dl %Dn %S %X Hlc HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast, %hb⟩
  let V := fun m => iprop(Q m ∗ U m)
  have hso : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X ⊣⊢
      obsInX bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γA.withPh π) (rtMeta c.cl tag' π bk.γB bk.P Ir V)) S X := by
    have hs := savedObs_wire c.cl tag' (γA.withPh π) bk Ir Q U S X
    simpa [Pkh, U, V, ApplyNames.withPh] using hs
  have hrt := obs_rtMeta c.cl tag' (γA.withPh π) π bk.γB bk.P hP (mvccW bk.gx) Ir V S X
  ihave HoV := hso.1 $$ Ho
  icases hrt.1 $$ HoV with ⟨HoM, #Hds⟩
  icases obsInX_floorLast c.cl γA π bk.γB bk.P hP (mvccW bk.gx) Ir V Dn S X $$ [HoM Hlast]
    with ⟨⟨%hle, #Hnew⟩, HoM, -⟩
  · iframe HoM Hlast
  have hs : uint.nat (metaIdx D) ≤ uint.nat (metaIdx S) := Nat.le_trans hb hle
  ihave Hnext : savedLast π0.q (uint.nat (metaIdx D)) S $$ []
  · iunfold savedLast; iframe Hnew; ipureintro; exact hs
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X $$ [HoM]
  · iapply hso.2; iapply hrt.2; iframe HoM Hds
  iunfold restartPendingKB at HK
  icases HK with (#Hret | ⟨HG, HK⟩)
  · imodintro; iframe Hnext Ho Hpr; iunfold restartPendingKB; ileft; iexact Hret
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  iunfold openSeedHkI at Hhook
  ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh π) TRow.triv (crLink γr lw k0 γil)) $$ []
  · iExactEq Hinv; rfl
  imod restartPendingGuard_hook γA π TRow.triv (crLink γr lw k0 γil) _
      (ilCertI γr k0 (uint.nat π0.m0.1) (rbData bk.P S) (bkImage.metaIdxOf S))
      _ hApp q $$ [$Hinv' $HG $Hb $Hhook] with ⟨HG, Hb, #Hil⟩
  ihave #Hil' : ilCertI γr k0 (uint.nat (metaIdx D)) (rbData bk.P S) (metaIdx S) $$ []
  · rw [← hmiD]; iExactEq Hil; rfl
  ihave Ho : obsInX bk.γB bk.P (mvccW bk.gx) Pkh S X $$ [Hw Hb Hrest]
  · iunfold obsInX; iframe Hw Hb Hrest
  ihave %hi0 : ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝ $$ []
  · by_cases h0S : uint.nat (metaIdx S) = 0
    · ihave %hr0 := openSeedHkI_zero_restImgI γr k0 γA π0 bk bk.γB S hz h0S $$ Hil
      ipureintro; intro _; exact hr0
    · ipureintro; intro h; exact absurd h h0S
  imod restartPrePubLend_obsInX_hkSavedRows Hp Hr c γr k0 tag tag' γA π bk ρ γst γret γs lw γil q Ir Q
      path hns hP hbp hclaim hc hpin A0 D S X hmπ hA0len hDclm hStOk hi0
      $$ [$Hpi $Hli $Hlc $HcertD $HA0 $HL $Hinv $Hil' $HG $Ho $Hpr] with ⟨HG, Ho, Hpr, Hres⟩
  icases Hres with (#Hret | Hrows)
  · imodintro; iframe Hnext Ho Hpr; iunfold restartPendingKB; ileft; iexact Hret
  · ihave #Hhk : srvHk γr k0 (uint.nat (metaIdx D)) bk.P S $$ []
    · iunfold srvHk; iapply ilCertI_to_ilCert; iExactEq Hil'; rfl
    ihave #Himg := hkSavedRows_image (GF := GF) c.γ γr k0 (uint.nat (metaIdx D)) bk.P S hp hc hpin
        $$ [$HL $Hhk $Hrows]
    imod srvHk_conf γr k0 (uint.nat (metaIdx D)) bk.P S hp hpin.1 bk.γB path hns $$ [$HL $Hhk] with Hconf
    ihave #Hcert : dbCertS c.γ tag' S $$ [Hconf]
    · iunfold dbCertS
      iframe Himg Hds
      have hcl' : γr.raft.raft.cl = c.γ.cl := by rw [hc]
      rw [← hcl']; iexact Hconf
    imod commit35_step c γc γb tag (uint.nat (metaIdx D)) Dl Dn S hb hle $$ Hcl HK Hcert with HK
    imodintro
    iframe Hnext Ho Hpr
    iunfold restartPendingKB; iright; iframe HG HK

end restartWire

end Perennial.EtcdGrove.etcd_dist.Skel
