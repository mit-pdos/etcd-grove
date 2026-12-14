/- Lean-first (no Rocq counterpart).
I-L. **The run consumer's side of the saved post-lock hook** (post-25, #92 7695938021, mismatch 2): the run
of the hook at `applyThreadQ γ q` and `□ srvCITriple` (the saved restart path's `HkS`), the analogue of
`hookSpec_runOpt` (`InvApplier.lean`) whose contract `hookSpec` takes `□ srvCITriple0`.
* `savedHookQReq q γ ci cl TM γw f`: what the run needs of the saved hook, stated here until agy-1's
  `savedHookQ` (`CISaved.lean`, branch `agy-sliceb-cut2`) lands: the same triple, word for word, so that
  `savedHookQ q … f ⊢ savedHookQReq q … f` is `iintro #H; iexact H` (or `rfl` after unfolding both).
* `savedHookQ_runQ` / `savedHookQ_runOpt`: the run, at a fixed share or at `applyThreadOpt γ qo` with
  `qo.getD (1/2) = q`; generic in the lock data `TM` (at the saved instance `rtMeta cl tag π γB P (Ir γB) (Q γB)`,
  the installed `Ir` and `Q` go through unchanged).
* `saved_triple_ready`: the triple at the batch's term `rtMax old r`, from the mirror (`rnMirrorA0`), the
  Ready's `rnRtOk` (the one `wp_ready_set` consumes) and the entry's pair (`rnMirrorA0_next`, `rnMirrorA0_triple`).
Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex

section savedRun
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. What the run consumer needs of the saved post-lock hook at the share `q`: `hookSpec`'s triple at
`applyThreadQ γ q` (no share binder) and `□ srvCITriple` (with `srvRtCert`) in place of `□ srvCITriple0`.
The body of agy-1's `savedHookQ` (pending); the explicit hypothesis of the saved run until it lands. -/
def savedHookQReq (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName)
    (f : val) : IProp GF :=
  iprop(∀ (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (rv : backend.RView),
    {{ batchLockInv γ TM ∗ applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendHalf γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗
        □ srvCITriple cl i t rt ∗
        ⌜γ.rd = true → b = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        rdHeld γ γ.ph.bn γ.ph.bP bl rtx rv }})

instance savedHookQReq_persistent (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (γw : GName) (f : val) : Persistent (savedHookQReq (GF := GF) q γ ci cl TM γw f) := by
  unfold savedHookQReq; infer_instance

/-- I-L. **The saved hook's run at the share `q`** (`hookSpec_runOpt` at `savedHookQReq` and `srvCITriple`): for a
caller holding the batch lock of the backend `d`, at `γ.rd = true` the run lends the holder's read
(`BL = apply.bkRd d`); at `γ.rd = false` nothing is lent and any `BL` is framed through. -/
theorem savedHookQ_runQ (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    savedHookQReq q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ srvCITriple cl i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗ U)
        BL := by
  cases hr : γ.rd
  · iintro #Hhook
    iapply mvcc.api.hookRun_lend
    iapply (mvcc.api.hookRun_of_triple _ _ _ _ _ hf)
    iunfold savedHookQReq at Hhook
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
    iunfold savedHookQReq at Hhook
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

/-- I-L. `savedHookQ_runQ` at `applyThreadOpt γ qo`, for the share the hook was built at (`qo.getD (1/2) = q`):
the shape of `hookSpec_runOpt`, which the run consumers (`EtcdServer__applyEntryNormal`, `EtcdServer__apply`) call. -/
theorem savedHookQ_runOpt (q : Qp) (qo : Option Qp) (hq : qo.getD (1 : Qp).half = q)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    savedHookQReq q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ srvCITriple cl i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf lw false ∗ U)
        BL := by
  simp only [applyThreadOpt_eq_Q, hq]
  exact savedHookQ_runQ q γ ci cl TM lw f d st i t rt b U BL hf hrd

/-- I-L. **The entry's triple at the batch's term** for the saved hook: the mirror before the Ready (`rnMirrorA0 γn
old m`), the Ready's `rnRtOk γn r n` (the one `wp_ready_set` consumes to raise `ciRaftTerm` to `rtMax old r`) and
the entry's pair, at an index within `max n γn.a0.length`, give `srvCITriple` at `rtMax old r` (with its
`srvRtCert`), and the mirror at the new term for the next batch. -/
theorem saved_triple_ready (γn : RNNames GF) (old r : w64) (m n : Nat) (i t : w64)
    (hk : uint.Z i ≤ (max n γn.a0.length : Int)) :
    rnMirrorA0 γn old m ∗ rnRtOk γn r n ∗ srvCIPair γn.node.cl i t ⊢
      rnMirrorA0 γn (rtMax old r) n ∗ srvCITriple γn.node.cl i t (rtMax old r) := by
  iintro ⟨#Hmir, #Hrdy, #Hp⟩
  ihave ⟨#Hmir', -⟩ := rnMirrorA0_next γn old r m n $$ [$Hmir $Hrdy]
  ihave #Htrip := rnMirrorA0_triple γn (rtMax old r) n i t hk $$ [$Hmir' $Hp]
  iframe Hmir' Htrip

end savedRun

end EtcdGrove
end Perennial
