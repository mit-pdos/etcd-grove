/- Lean-first (no Rocq counterpart).
I-L. **The run consumer's side of the saved post-lock hook** (post-25, #92 7695938021, mismatch 2): the run
of the hook at `applyThreadQ γ q` and `□ srvCITriple` (the saved restart path's `HkS`), the analogue of
`hookSpec_runOpt` (`InvApplier.lean`) whose contract `hookSpec` takes `□ srvCITriple0`.
* `savedHookQ_runQ` / `savedHookQ_runOpt`: the run, at a fixed share or at `applyThreadOpt γ qo` with
  `qo.getD (1/2) = q`; generic in the lock data `TM` (at the saved instance `rtMeta cl tag π γB P (Ir γB) (Q γB)`,
  the installed `Ir` and `Q` go through unchanged).
* `saved_triple_ready`: the triple at the batch's term `rtMax old r`, from the mirror (`rnMirrorA0`), the
  Ready's `rnRtOk` (the one `wp_ready_set` consumes) and the entry's pair (`rnMirrorA0_next`, `rnMirrorA0_triple`).
Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HookAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyTripKit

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

/-- I-L. **The saved hook's run at the share `q`** (`hookSpec_runOpt` at `savedHookQ` and `srvCITriple`): for a
caller holding the batch lock of the backend `d`, at `γ.rd = true` the run lends the holder's read
(`BL = apply.bkRd d`); at `γ.rd = false` nothing is lent and any `BL` is framed through. -/
theorem savedHookQ_runQ (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    savedHookQ q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ srvCITriple cl i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL := by
  cases hr : γ.rd
  · iintro #Hhook
    iapply mvcc.api.hookRun_lend
    iapply (mvcc.api.hookRun_of_triple _ _ _ _ _ hf)
    iunfold savedHookQ at Hhook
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
    iunfold savedHookQ at Hhook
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

/-- I-L. `savedHookQ_runQ` at `applyThreadOpt γ qo`, for the share the hook was built at (`qo.getD (1/2) = q`):
the shape of `hookSpec_runOpt`, which the run consumers (`EtcdServer__applyEntryNormal`, `EtcdServer__apply`) call. -/
theorem savedHookQ_runOpt (q : Qp) (qo : Option Qp) (hq : qo.getD (1 : Qp).half = q)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    savedHookQ q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ srvCITriple cl i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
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

/-- I-L. agy-1's `savedHookQ` is `hookAt` at `srvCITriple` (the saved instance of the apply chain's `HkS` law). -/
theorem savedHookQ_eq_hookAt (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (γw : GName) (f : val) :
    savedHookQ (GF := GF) q γ ci cl TM γw f = hookAt (srvCITriple cl) q γ ci cl TM γw f := rfl

/-- I-L. (layer C) **The saved kit**: `applyAll`'s triple kit at `srvCITriple`, from the restart mirror
(`rnMirrorA0`; each batch through `saved_triple_ready`). -/
theorem ciTripKit_saved (γn : RNNames GF) (rtm : w64) (m : Nat) :
    rnMirrorA0 γn rtm m ⊢ ciTripKit (srvCITriple γn.node.cl) γn.node.cl γn rtm := by
  iintro #Hmir
  iunfold ciTripKit
  imodintro
  iintro %rt %n #Hr %_
  iunfold ciTripUpTo
  imodintro
  iintro %i %hi
  iunfold ciTripAt
  iintro %t #Hp
  ihave ⟨-, #Ht⟩ := saved_triple_ready γn rtm rt m n i t (by push_cast; omega) $$ [$Hmir $Hr $Hp]
  iexact Ht

/-- I-L. (layer C) **The saved raise kit**: from the boot seal at `opened ≤ |γn.a0|` (`wp_ready_set`'s argument,
`raise_saved`). -/
theorem ciRaiseKit_saved (g : GName) (γn : RNNames GF) (γ : ApplyNames) (rtm opened : w64)
    (ha0 : uint.Z opened ≤ (γn.a0.length : Int)) :
    bootSeal g opened ⊢ ciRaiseKit (ciSaved g γn.node.cl γ) γn rtm := by
  iintro #Hseal
  iunfold ciRaiseKit
  imodintro
  iintro %r %n #Hready
  iapply raise_saved g γn.node.cl γ rtm r
  iunfold rnRtOk at Hready
  icases Hready with ⟨-, (⟨%hz, -⟩ | ⟨%c, #Hc, -, %ha, -⟩)⟩
  · ileft; ipureintro; word
  iright; iexists c; iframe Hc
  iintro !> - %k Hbi
  iunfold bootSeal at Hseal
  ihave %hk := Hseal $$ %k Hbi
  ipureintro; omega

/-- I-L. (D1 (b)) **The saved reload**: the installed image's pair at a nonzero mirror certified for its index. -/
theorem ciSaved_reload (g : GName) (cl : Cluster) (greg gdn : GName) (j tI rt : w64) (hrt : rt ≠ W64 0) :
    □ srvCIPair (GF := GF) cl j tI ∗ srvRtCert cl j rt ⊢ ciSavedAt g cl greg gdn j tI rt := by
  iintro ⟨#Hp, #Hc⟩
  iunfold ciSavedAt
  isplitl
  · iunfold srvCIP; iframe Hp; ileft; ipureintro; exact hrt
  iright; iexact Hc

/-- I-L. (D1 (b), codex-1's check) The saved reload from the batch's `rnRtOk` at a nonzero term covering the index. -/
theorem ciSaved_reload_rtOk (g : GName) (γn : RNNames GF) (greg gdn : GName) (j tI rt : w64) (n : Nat)
    (hrt : rt ≠ W64 0) (hj : uint.nat j ≤ n) :
    □ srvCIPair (GF := GF) γn.node.cl j tI ∗ rnRtOk γn rt n ⊢ ciSavedAt g γn.node.cl greg gdn j tI rt := by
  iintro ⟨#Hp, #Hr⟩
  iapply (ciSaved_reload g γn.node.cl greg gdn j tI rt hrt)
  iframe Hp
  iunfold rnRtOk at Hr
  icases Hr with ⟨-, (⟨%hz, -⟩ | ⟨%c, #Hc, %hn, -, -⟩)⟩
  · exact absurd hz hrt
  iunfold srvRtCert
  iexists c; iframe Hc; ipureintro
  have := uint_nat_eq j; omega

/-- I-L. (layer C, C3) **The saved mirror row** (`applyResRL`'s `MirK` for the saved instance): the restart mirror
`rnMirrorA0` and a boot seal at an index within the boot log. -/
def savedMirK (g : GName) (γn : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(rnMirrorA0 γn rt n ∗ ∃ opened : w64, ⌜uint.Z opened ≤ (γn.a0.length : Int)⌝ ∗ bootSeal g opened)

instance savedMirK_persistent (g : GName) (γn : RNNames GF) (rt : w64) (n : Nat) :
    Persistent (savedMirK (GF := GF) g γn rt n) := by
  unfold savedMirK; infer_instance

/-- I-L. (C3) **The saved row's seed**, before the Ready loop: `rnMirrorA0_seed` and the boot's seal. -/
theorem savedMirK_seed (g : GName) (γ : RNNames GF) (A : List EntryModel) (opened : w64)
    (hpos : 0 < max A.length γ.a0.length → γ.t0 ≠ W64 0) (ha0 : uint.Z opened ≤ (γ.a0.length : Int)) :
    rnLoopTok γ A ∗
      (⌜γ.a0.length = 0⌝ ∨ ∃ c : w64, committedAtTerm γ.node.cl srvClusterN γ.t0 c ∗
        ⌜(γ.a0.length : Int) ≤ uint.Z c⌝) ∗ bootSeal g opened ⊢
      rnLoopTok γ A ∗ savedMirK g γ γ.t0 A.length := by
  iintro ⟨Hloop, #Hboot, #Hseal⟩
  icases rnMirrorA0_seed γ A hpos $$ [$Hloop $Hboot] with ⟨Hloop, #Hmir⟩
  iframe Hloop
  iunfold savedMirK
  iframe Hmir
  iexists opened; iframe Hseal; ipureintro; exact ha0

/-- I-L. (C3) **The saved row's kits** (`run_job_body`'s `hKit` at `CIPc := ciSavedAt g`, `Tripc := srvCITriple`). -/
theorem savedMirK_kit (g : GName) (γ : ApplyNames) (γn : RNNames GF) (rtm : w64) (n : Nat) :
    savedMirK (GF := GF) g γn rtm n ⊢
      ciTripKit (srvCITriple γn.node.cl) γn.node.cl γn rtm ∗
      ciRaiseKit (ciSavedAt g γn.node.cl γ.reg γ.dn) γn rtm := by
  iintro #H
  iunfold savedMirK at H
  icases H with ⟨#Hmir, %opened, %ha0, #Hseal⟩
  isplitr
  · iapply (ciTripKit_saved γn rtm n); iexact Hmir
  have heq : ciSavedAt (GF := GF) g γn.node.cl γ.reg γ.dn = ciSaved g γn.node.cl γ := by
    funext k tm rt; rfl
  rw [heq]
  iapply (ciRaiseKit_saved g γn γ rtm opened ha0); iexact Hseal

/-- I-L. (C3) **The saved row after a batch** (`run_job_body`'s `hNext`): `rnMirrorA0_next`, the seal kept. -/
theorem savedMirK_next (g : GName) (γn : RNNames GF) (old r : w64) (m n : Nat) :
    savedMirK (GF := GF) g γn old m ∗ rnRtOk γn r n ⊢ savedMirK g γn (rtMax old r) n := by
  iintro ⟨#H, #Hr⟩
  iunfold savedMirK at H
  icases H with ⟨#Hmir, #Hs⟩
  ihave ⟨#Hmir', -⟩ := rnMirrorA0_next γn old r m n $$ [$Hmir $Hr]
  iunfold savedMirK
  iframe Hmir' Hs

/-- I-L. (ledger "Amendment D1 revoke and reload certificate") **The snapshot job's raft-term certificate at the
saved instance** (`run.wp_proofLink`'s `hRtC` at `MirK := savedMirK g`, `RtC := srvRtCert`): `rnMirror`'s committed
arm (the zero arm excluded by `rt ≠ 0`) is `srvRtCert` at the index; the row is not needed. -/
theorem runRtCLaw_saved (g : GName) :
    runRtCLaw (GF := GF) (savedMirK g) (fun cl j rt => srvRtCert cl j rt) := by
  intro γn rt j hrt
  iintro ⟨#Hm, -⟩
  iunfold rnMirror at Hm
  icases Hm with ⟨-, (%hz | ⟨%c, #Hc, %hn⟩)⟩
  · exact absurd hz.1 hrt
  imodintro
  iunfold srvRtCert
  iexists c; iframe Hc; ipureintro
  have := uint_nat_eq j; omega

end savedRun

end EtcdGrove
end Perennial
