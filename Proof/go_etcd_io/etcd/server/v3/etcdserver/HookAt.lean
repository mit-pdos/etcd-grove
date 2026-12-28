/- Lean-first (no Rocq counterpart).
I-L. **The post-lock hook's contract at one share and a triple predicate** (#92 7696196499, option (b), layer A;
ledger "The apply chain takes the CI, triple and hook predicates"): `hookAt Trip q` is `hookSpec`'s triple at the share
`q` and `□ Trip i t rt` in place of `□ srvCITriple0 cl i t rt`. `hookSpec … ⊢ hookAt (srvCITriple0 cl) q …`
(`hookSpec_hookAt`); agy-1's `savedHookQ q … = hookAt (srvCITriple cl) q …` (`SavedHookRun.lean`). `hookAt_runQ`/
`hookAt_runOpt`: the run of `hookSpec_runOpt`, generic in `Trip`. Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex

section hookAt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. The post-lock hook's contract at the share `q` and the triple predicate `Trip`. -/
def hookAt (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (γw : GName) (f : val) : IProp GF :=
  iprop(∀ (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView)
      (nz : Bool),
    {{ batchLockInv γ TM ∗ applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendRead γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗
        □ Trip i t rt ∗
        ⌜hookRdOk γ st b bl nz⌝ ∗ hookRd γ nz bl rtx nm rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        hookRd γ nz bl rtx nm rv }})

instance hookAt_persistent (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (γw : GName) (f : val) : Persistent (hookAt (GF := GF) Trip q γ ci cl TM γw f) := by
  unfold hookAt; infer_instance

/-- I-L. `hookSpec` (every share, `srvCITriple0`) at one share. -/
theorem hookSpec_hookAt (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName)
    (f : val) : hookSpec (GF := GF) γ ci cl TM γw f ⊢ hookAt (srvCITriple0 cl) q γ ci cl TM γw f := by
  iintro #H
  iunfold hookSpec at H
  iunfold hookAt
  iintro %st %i %t %rt %b %bl %rtx %nm %rv %nz
  ihave #H2 := H $$ %q %st %i %t %rt %b %bl %rtx %nm %rv %nz
  iexact H2

/-- I-L. **The hook's run at the share `q` and the triple `Trip`** (`hookSpec_runOpt` at `hookAt`): for a
caller holding the batch lock of the backend `d`, at `γ.rd = true` the run lends the holder's read
(`BL = apply.bkRd d`); at `γ.rd = false` nothing is lent and any `BL` is framed through. -/
theorem hookAt_runQ (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    hookAt Trip q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL := by
  cases hr : γ.rd
  · iintro #Hhook
    iapply mvcc.api.hookRun_lend
    iapply (mvcc.api.hookRun_of_triple _ _ _ _ _ hf)
    iunfold hookAt at Hhook
    ihave #Hh := Hhook $$ %st %i %t %rt %b %Loc.null %Loc.null %(default : backend.DBNames) %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) %false
    rw [hookRd_false, rdHeld_false γ γ.ph.bn γ.ph.bP Loc.null Loc.null _ _ hr]
    imodintro
    iintro %Φ !> ⟨HP, Hst, Happ, Hrtm, Hbe, Hl, %Hf, #Hct, Hu⟩ HΦ
    iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl] [Hu HΦ]
    · iframe HP Hst Happ Hrtm Hbe Hl Hct
      isplitr
      · ipureintro; exact Hf
      isplitr
      · ipureintro; exact ⟨fun h => Bool.noConfusion h, fun _ h => absurd (hr ▸ h) (by decide)⟩
      iempintro
    inext
    iintro ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, -⟩
    iapply HΦ
    iframe Hdone Hst Happ Hrtm Hbe Hl Hu
  · obtain ⟨hn, hp, hb, hBL⟩ := hrd hr
    subst hBL
    rw [mvcc.api.hookRun_some _ _ _ _ _ hf]
    iintro #Hhook
    iunfold hookAt at Hhook
    iintro !> %rtx %rv %Φ !> ⟨HP, ⟨Hst, Happ, Hrtm, Hbe, Hl, %Hf, #Hct, Hu⟩, Hbl⟩ HΦ
    iunfold apply.bkRd at Hbl
    iunfold backend.rtHeldBL at Hbl
    icases Hbl with ⟨%nm, Hbl⟩
    ihave #Hh := Hhook $$ %st %i %t %rt %b %d.be %rtx %nm %rv %false
    rw [hookRd_false, rdHeld_true γ γ.ph.bn γ.ph.bP d.be rtx nm rv hr, hn, hp]
    iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl Hbl] [Hu HΦ]
    · iframe HP Hst Happ Hrtm Hbe Hl Hct Hbl
      ipureintro; exact ⟨Hf, fun h => Bool.noConfusion h, fun _ _ => hb⟩
    inext
    iintro ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hbl⟩
    ihave Hbl := backend.rtHeldBL_intro d.γB d.P d.be rtx rv $$ Hbl
    iapply HΦ
    iframe Hdone Hst Happ Hrtm Hbe Hl Hu Hbl

/-- A loaded state whose effective index is at least 1 has a non-zero index. -/
theorem loaded_k_ne (γ : ApplyNames) (st : ApplyState) (hl : stLoaded γ st = st)
    (h1 : 1 ≤ uint.Z (ciEff γ st.k)) : st.k ≠ W64 0 := by
  intro hk
  unfold ciEff at h1
  rw [if_pos hk, stLoaded_self_k0 γ st hl hk] at h1
  exact absurd h1 (by decide)

/-- **The hook's run at a non-zero index** (2026-12-27): nothing need be lent, at either read mode; any `BL` is framed
through. (The auth store's write chain and the auth queries, whose sections lend no read: `apply.noRd`.) -/
theorem hookAt_runNZ (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil) (h1 : 1 ≤ uint.Z (ciEff γ st.k)) :
    hookAt Trip q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL := by
  iintro #Hhook
  iapply mvcc.api.hookRun_lend
  iapply (mvcc.api.hookRun_of_triple _ _ _ _ _ hf)
  iunfold hookAt at Hhook
  ihave #Hh := Hhook $$ %st %i %t %rt %b %Loc.null %Loc.null %(default : backend.DBNames) %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) %true
  rw [hookRd_true]
  imodintro
  iintro %Φ !> ⟨HP, Hst, Happ, Hrtm, Hbe, Hl, %Hf, #Hct, Hu⟩ HΦ
  iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl] [Hu HΦ]
  · iframe HP Hst Happ Hrtm Hbe Hl Hct
    isplitr
    · ipureintro; exact Hf
    isplitr
    · ipureintro; exact ⟨fun _ => loaded_k_ne γ st Hf.2.2.2.2 h1, fun h => Bool.noConfusion h⟩
    iempintro
  inext
  iintro ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, -⟩
  iapply HΦ
  iframe Hdone Hst Happ Hrtm Hbe Hl Hu

/-- I-L. `hookAt_runQ` at `applyThreadOpt γ qo`, for the share the hook was built at (`qo.getD (1/2) = q`):
the shape of `hookSpec_runOpt`, which the run consumers (`EtcdServer__applyEntryNormal`, `EtcdServer__apply`) call. -/
theorem hookAt_runOpt (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (qo : Option Qp) (hq : qo.getD (1 : Qp).half = q)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    hookAt Trip q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL := by
  simp only [applyThreadOpt_eq_Q, hq]
  exact hookAt_runQ Trip q γ ci cl TM lw f d st i t rt b U BL hf hrd

/-- `hookAt_runOpt` for a section that lends the holder's read or runs the hook at a non-zero index. -/
theorem hookAt_runOptNZ (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (qo : Option Qp) (hq : qo.getD (1 : Qp).half = q)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be)
    (hBL : BL = apply.bkRd d ∨ 1 ≤ uint.Z (ciEff γ st.k)) :
    hookAt Trip q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL := by
  rcases hBL with hBL | h1
  · exact hookAt_runOpt Trip q qo hq γ ci cl TM lw f d st i t rt b U BL hf
      (fun hr => ⟨(hrd hr).1, (hrd hr).2.1, (hrd hr).2.2, hBL⟩)
  · simp only [applyThreadOpt_eq_Q, hq]
    exact hookAt_runNZ Trip q γ ci cl TM lw f st i t rt b U BL hf h1

/-- I-L. (layer B) **The triple supply at an entry**: the triple predicate `Trip` at the raft term `rt` for the
committed pair of index `i` (the apply chain's pre; the run loop pays for it from its mirror). -/
def ciTripAt (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt i : w64) : IProp GF :=
  iprop(∀ t : w64, srvCIPair cl i t -∗ Trip i t rt)

/-- I-L. The default supply: `srvCITriple0` from a nonzero term. -/
theorem ciTripAt_zero (cl : Cluster) (rt i : w64) (hrt : rt ≠ W64 0) :
    ⊢ ciTripAt (GF := GF) (srvCITriple0 cl) cl rt i := by
  iunfold ciTripAt
  iintro %t #Hp
  iunfold srvCITriple0
  iframe Hp
  ipureintro; exact hrt

/-- I-L. (layer B) **The apply chain's laws on its CI, triple and hook predicates**: the stored hook runs at
`hookAt (Tripc cl) q`, and a triple is the index's pair predicate (the deferred `SetConsistentIndex`'s store). -/
def ciKitOk (q : Qp) (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF) : Prop :=
  (∀ γ ci cl TM lw f, HkS γ ci cl TM lw f ⊢ hookAt (Tripc cl) q γ ci cl TM lw f) ∧
  (∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt)

/-- I-L. The defaults' laws (`hookSpec_hookAt`, `srvCIP_of_triple0`). -/
theorem ciKitOk_default (q : Qp) : ciKitOk (GF := GF) q srvCIP srvCITriple0 hookSpec :=
  ⟨fun γ ci cl TM lw f => hookSpec_hookAt q γ ci cl TM lw f,
   fun cl greg gdn i t rt => srvCIP_of_triple0 cl greg gdn i t rt⟩

/-- I-L. (layer B2) **The supply up to `B`**: the triple at every index at most `B`. -/
def ciTripUpTo (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (B : Int) : IProp GF :=
  iprop(□ ∀ i : w64, ⌜uint.Z i ≤ B⌝ -∗ ciTripAt Trip cl rt i)

instance ciTripUpTo_persistent (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (B : Int) :
    Persistent (ciTripUpTo (GF := GF) Trip cl rt B) := by
  unfold ciTripUpTo; infer_instance

/-- I-L. (layer B2) **A batch's supply** (`apply`'s, `applyEntries`'): the supply up to a bound `B` above every
index of the batch (the consistent index's load is the load row's, `ciLoadSupC`). -/
def ciTripSup (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (ms : List EntryModel) : IProp GF :=
  iprop(∃ B : Int, ⌜∀ m ∈ ms, uint.Z m.index ≤ B⌝ ∗ ciTripUpTo Trip cl rt B)

instance ciTripSup_persistent (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64)
    (ms : List EntryModel) : Persistent (ciTripSup (GF := GF) Trip cl rt ms) := by
  unfold ciTripSup; infer_instance

/-- I-L. The default supply, from a nonzero term (`B := 2^64`). -/
theorem ciTripSup_zero (cl : Cluster) (rt : w64) (ms : List EntryModel)
    (hrt : rt ≠ W64 0) : ⊢ ciTripSup (GF := GF) (srvCITriple0 cl) cl rt ms := by
  iunfold ciTripSup
  iexists (2 ^ 64 : Int)
  isplitr
  · ipureintro
    intro m _
    have : uint.Z m.index < 2 ^ 64 := by word
    omega
  iunfold ciTripUpTo
  imodintro
  iintro %i %_
  iapply (ciTripAt_zero cl rt i hrt)

/-- I-L. An empty batch's supply (`B := -1`). -/
theorem ciTripSup_nil (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) :
    ⊢ ciTripSup (GF := GF) Trip cl rt [] := by
  iunfold ciTripSup
  iexists (-1 : Int)
  isplitr
  · ipureintro
    exact fun m hm => absurd hm (List.not_mem_nil)
  iunfold ciTripUpTo
  imodintro
  iintro %i %hi
  exfalso
  have : 0 ≤ uint.Z i := by word
  omega

/-- I-L. A sub-batch's supply (the cut of `applyEntries`). -/
theorem ciTripSup_sub (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64)
    (ms ms' : List EntryModel) (h : ∀ m ∈ ms', m ∈ ms) :
    ciTripSup (GF := GF) Trip cl rt ms ⊢ ciTripSup Trip cl rt ms' := by
  iunfold ciTripSup
  iintro ⟨%B, %hB, #Hu⟩
  iexists B
  iframe Hu
  ipureintro
  exact fun m hm => hB m (h m hm)

/-- I-L. A batch entry's triple supply (`applyEntryNormal`'s pre). -/
theorem ciTripSup_at (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64)
    (ms : List EntryModel) (m : EntryModel) (hm : m ∈ ms) :
    ciTripSup (GF := GF) Trip cl rt ms ⊢ □ ciTripAt Trip cl rt m.index := by
  iunfold ciTripSup
  iintro ⟨%B, %hB, #Hu⟩
  iunfold ciTripUpTo at Hu
  imodintro
  iapply Hu
  ipureintro; exact hB m hm

/-- I-L. (layer B2) **The load row** of `apply`'s loop: the consistent index's load supply, and, unless loaded, the
boot pair's CI predicate at the mirror (`wp_ci_getOpt`'s). -/
def ciLoadSupC (CIP : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames) (st : ApplyState) (rt : w64) :
    IProp GF :=
  iprop(ciLoadSup cl γ st ∗ (⌜stLoaded γ st = st⌝ ∨ □ CIP γ.m0.1 γ.m0.2 rt))

instance ciLoadSupC_persistent (CIP : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames)
    (st : ApplyState) (rt : w64) : Persistent (ciLoadSupC (GF := GF) CIP cl γ st rt) := by
  unfold ciLoadSupC; infer_instance

theorem ciLoadSupC_of_loaded (CIP : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames)
    (st : ApplyState) (rt : w64) (h : stLoaded γ st = st) : ⊢ ciLoadSupC (GF := GF) CIP cl γ st rt := by
  iunfold ciLoadSupC
  isplitr
  · iapply (ciLoadSup_of_loaded cl γ st h)
  ileft; ipureintro; exact h

theorem ciLoadSupC_sup (CIP : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames)
    (st : ApplyState) (rt : w64) : ciLoadSupC (GF := GF) CIP cl γ st rt ⊢ ciLoadSup cl γ st := by
  iunfold ciLoadSupC
  iintro ⟨#H, -⟩
  iexact H

theorem ciLoadSupC_get (CIP : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames)
    (st : ApplyState) (rt : w64) :
    ciLoadSupC (GF := GF) CIP cl γ st rt ⊢ ⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ CIP γ.m0.1 γ.m0.2 rt := by
  iunfold ciLoadSupC
  iintro ⟨-, (%h | #H)⟩
  · ileft; ipureintro; exact stLoaded_self_k0 γ st h
  · iright; iexact H

/-- I-L. The default load row, at any mirror (`ciLoadSup_get`'s boot pair through `bootIdx`). -/
theorem ciLoadSupC_of_sup (cl : Cluster) (γ : ApplyNames) (st : ApplyState) (rt : w64) :
    ciLoadSup (GF := GF) cl γ st ⊢ ciLoadSupC (srvCIP cl γ.reg γ.dn) cl γ st rt := by
  iintro #H
  ihave #Hg := ciLoadSup_get cl γ st rt $$ H
  iunfold ciLoadSupC
  iframe H
  icases Hg with (%h | #Hc)
  · ileft; ipureintro; exact stLoaded_self_of_k0 γ st h
  · iright; iexact Hc

end hookAt

end EtcdGrove
end Perennial
