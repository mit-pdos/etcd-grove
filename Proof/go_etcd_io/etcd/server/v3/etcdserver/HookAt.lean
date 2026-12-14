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
  iprop(∀ (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (rv : backend.RView),
    {{ batchLockInv γ TM ∗ applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendHalf γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗
        □ Trip i t rt ∗
        ⌜γ.rd = true → b = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        rdHeld γ γ.ph.bn γ.ph.bP bl rtx rv }})

instance hookAt_persistent (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (γw : GName) (f : val) : Persistent (hookAt (GF := GF) Trip q γ ci cl TM γw f) := by
  unfold hookAt; infer_instance

/-- I-L. `hookSpec` (every share, `srvCITriple0`) at one share. -/
theorem hookSpec_hookAt (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName)
    (f : val) : hookSpec (GF := GF) γ ci cl TM γw f ⊢ hookAt (srvCITriple0 cl) q γ ci cl TM γw f := by
  iintro #H
  iunfold hookSpec at H
  iunfold hookAt
  iintro %st %i %t %rt %b %bl %rtx %rv
  ihave #H2 := H $$ %q %st %i %t %rt %b %bl %rtx %rv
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
        iprop(applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗ U)
        BL := by
  cases hr : γ.rd
  · iintro #Hhook
    iapply mvcc.api.hookRun_lend
    iapply (mvcc.api.hookRun_of_triple _ _ _ _ _ hf)
    iunfold hookAt at Hhook
    ihave #Hh := Hhook $$ %st %i %t %rt %b %Loc.null %Loc.null %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf))
    rw [rdHeld_false γ γ.ph.bn γ.ph.bP Loc.null Loc.null _ hr]
    imodintro
    iintro %Φ !> ⟨HP, Hst, Happ, Hrtm, Hbe, Hl, %Hf, #Hct, Hu⟩ HΦ
    iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl] [Hu HΦ]
    · iframe HP Hst Happ Hrtm Hbe Hl Hct
      isplitr
      · ipureintro; exact Hf
      isplitr
      · ipureintro; intro h; exact absurd (hr ▸ h) (by decide)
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
    ihave #Hh := Hhook $$ %st %i %t %rt %b %d.be %rtx %rv
    rw [rdHeld_true γ γ.ph.bn γ.ph.bP d.be rtx rv hr, hn, hp]
    iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl Hbl] [Hu HΦ]
    · iframe HP Hst Happ Hrtm Hbe Hl Hct Hbl
      ipureintro; exact ⟨Hf, fun _ => hb⟩
    inext
    iintro ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hbl⟩
    iapply HΦ
    iframe Hdone Hst Happ Hrtm Hbe Hl Hu Hbl

/-- I-L. `hookAt_runQ` at `applyThreadOpt γ qo`, for the share the hook was built at (`qo.getD (1/2) = q`):
the shape of `hookSpec_runOpt`, which the run consumers (`EtcdServer__applyEntryNormal`, `EtcdServer__apply`) call. -/
theorem hookAt_runOpt (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (qo : Option Qp) (hq : qo.getD (1 : Qp).half = q)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    hookAt Trip q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗ U)
        BL := by
  simp only [applyThreadOpt_eq_Q, hq]
  exact hookAt_runQ Trip q γ ci cl TM lw f d st i t rt b U BL hf hrd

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
index of the batch and, the batch non-empty, above an unloaded non-zero boot index (the consistent index's load). -/
def ciTripSup (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (γ : ApplyNames) (st : ApplyState)
    (ms : List EntryModel) : IProp GF :=
  iprop(∃ B : Int, ⌜(∀ m ∈ ms, uint.Z m.index ≤ B) ∧
      (ms ≠ [] → st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ B)⌝ ∗ ciTripUpTo Trip cl rt B)

instance ciTripSup_persistent (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (γ : ApplyNames)
    (st : ApplyState) (ms : List EntryModel) : Persistent (ciTripSup (GF := GF) Trip cl rt γ st ms) := by
  unfold ciTripSup; infer_instance

/-- I-L. The default supply, from a nonzero term (`B := 2^64`). -/
theorem ciTripSup_zero (cl : Cluster) (rt : w64) (γ : ApplyNames) (st : ApplyState) (ms : List EntryModel)
    (hrt : rt ≠ W64 0) : ⊢ ciTripSup (GF := GF) (srvCITriple0 cl) cl rt γ st ms := by
  iunfold ciTripSup
  iexists (2 ^ 64 : Int)
  isplitr
  · ipureintro
    refine ⟨fun m _ => ?_, fun _ _ _ => ?_⟩
    · have : uint.Z m.index < 2 ^ 64 := by word
      omega
    · have : uint.Z γ.m0.1 < 2 ^ 64 := by word
      omega
  iunfold ciTripUpTo
  imodintro
  iintro %i %_
  iapply (ciTripAt_zero cl rt i hrt)

/-- I-L. An empty batch's supply (`B := -1`). -/
theorem ciTripSup_nil (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (γ : ApplyNames)
    (st : ApplyState) : ⊢ ciTripSup (GF := GF) Trip cl rt γ st [] := by
  iunfold ciTripSup
  iexists (-1 : Int)
  isplitr
  · ipureintro
    exact ⟨fun m hm => absurd hm (List.not_mem_nil), fun h => absurd rfl h⟩
  iunfold ciTripUpTo
  imodintro
  iintro %i %hi
  exfalso
  have : 0 ≤ uint.Z i := by word
  omega

/-- I-L. A sub-batch's supply (the cut of `applyEntries`). -/
theorem ciTripSup_sub (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (γ : ApplyNames)
    (st : ApplyState) (ms ms' : List EntryModel) (h : ∀ m ∈ ms', m ∈ ms) (hne : ms' ≠ [] → ms ≠ []) :
    ciTripSup (GF := GF) Trip cl rt γ st ms ⊢ ciTripSup Trip cl rt γ st ms' := by
  iunfold ciTripSup
  iintro ⟨%B, %hB, #Hu⟩
  iexists B
  iframe Hu
  ipureintro
  exact ⟨fun m hm => hB.1 m (h m hm), fun h' => hB.2 (hne h')⟩

/-- I-L. A batch entry's triple supply (`applyEntryNormal`'s pre). -/
theorem ciTripSup_at (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (rt : w64) (γ : ApplyNames)
    (st : ApplyState) (ms : List EntryModel) (m : EntryModel) (hm : m ∈ ms) :
    ciTripSup (GF := GF) Trip cl rt γ st ms ⊢ □ ciTripAt Trip cl rt m.index := by
  iunfold ciTripSup
  iintro ⟨%B, %hB, #Hu⟩
  iunfold ciTripUpTo at Hu
  imodintro
  iapply Hu
  ipureintro; exact hB.1 m hm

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

/-- I-L. The load row from the load supply and the batch's supply, through the CI law (`ciKitOk`'s second). -/
theorem ciLoadSupC_intro (Trip : w64 → w64 → w64 → IProp GF) (CIP : w64 → w64 → w64 → IProp GF)
    (hT : ∀ i t rt, Trip i t rt ⊢ CIP i t rt) (cl : Cluster) (γ : ApplyNames) (st : ApplyState)
    (rt : w64) (ms : List EntryModel) (hne : ms ≠ []) :
    ciLoadSup (GF := GF) cl γ st ∗ ciTripSup Trip cl rt γ st ms ⊢ ciLoadSupC CIP cl γ st rt := by
  iintro ⟨#Hld, #Hs⟩
  iunfold ciLoadSupC
  iframe Hld
  ihave #Hld2 := Hld
  iunfold ciLoadSup at Hld2
  icases Hld2 with (%hl | ⟨#Hp, -⟩)
  · ileft; ipureintro; exact hl
  by_cases h0 : st.k = W64 0 → γ.m0.1 = W64 0
  · ileft; ipureintro; exact stLoaded_self_of_k0 γ st h0
  have hk : st.k = W64 0 := by
    by_cases hk : st.k = W64 0
    · exact hk
    · exact absurd (fun h => absurd h hk) h0
  have hm0 : γ.m0.1 ≠ W64 0 := fun hz => h0 (fun _ => hz)
  iunfold ciTripSup at Hs
  icases Hs with ⟨%B, %hB, #Hu⟩
  iunfold ciTripUpTo at Hu
  ihave #Ht := Hu $$ %γ.m0.1 %(hB.2 hne hk hm0)
  iunfold ciTripAt at Ht
  iright; imodintro
  iapply (hT _ _ _)
  iapply Ht; iexact Hp

end hookAt

end EtcdGrove
end Perennial
