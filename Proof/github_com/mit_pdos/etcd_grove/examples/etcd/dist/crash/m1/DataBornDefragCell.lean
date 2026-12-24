/- Publish and lend the running backend of a crash member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragPermit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Defragment
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHook

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section hook
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF) (eqD : Data → Data → Prop)
    (L : GooseLocalGS GF) (g : DataGB) (γd γf key : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (B : BNames) (J : Ino)

/-- The member invariant retains half the path and the writer key.
The code half and idle permission enter the server cell. -/
theorem bornDefrag_cell_alloc (s : Loc) (γbe γlv : GName) (d : mvcc.KBReal)
    (md : BMode .hasLC GF) (hmd : md.tagOf.isSome) (E : CoPset) (qd : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dghostVar γbe (.own qd) (bkKey d) ∗ srvBeDfAt d (config.backendPathOf c.dd) md ∗
      bPathQ d.γB.db (config.backendPathOf c.dd) (1 : Qp).half J ∗ tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗
      runWriterB c L γf g.γb r d.γB (some ρ) ∗ runMoveCellB L r.1 r.2.1 d.γB ∗
      runCellFreeB γf key r ρ ⊢ |={E}=>
      ∃ γs : GName, srvDfCellQ s γbe γlv γs (config.backendPathOf c.dd)
        (tmpCell (atCtxD L) (config.snapDirOf c.dd)) (runDefragPermitB c img eqD L γd γf key WLb) true qd := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hg, #Hbe, Hp, HT, #Hs, #Hw, #Hc, Hr⟩
  ihave #Hb := Hbe
  iunfold srvBeDfAt at Hb
  icases Hb with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, #Hfile, -⟩
  iunfold bFile at Hfile
  icases Hfile with ⟨-, %hns⟩
  have halloc := srvDfCell_alloc s γbe γlv (config.backendPathOf c.dd)
    (tmpCell (atCtxD L) (config.snapDirOf c.dd)) (runDefragPermitB c img eqD L γd γf key WLb) d md J E qd
  simp only [hmd, srvDfPathQ, ↓reduceIte] at halloc
  iapply halloc $$ [$Hg $Hbe $Hp $HT Hr]
  iunfold runDefragPermitB
  iexists g, r, ρ; iframe Hs Hw Hc Hr; ipureintro; exact hns.1

/-- Every lend uses the writer in the cell at that moment. The writer
selected by a later snapshot may have a new token and inode. -/
theorem bornDefrag_cell_lend [FsNoErrAll] (s : Loc) (γbe γlv γs : GName)
    (d : mvcc.KBReal) (md : BMode .hasLC GF) (hmd : md.tagOf.isSome) (qg ql : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    srvDfCell s γbe γlv γs (config.backendPathOf c.dd)
      (tmpCell (atCtxD L) (config.snapDirOf c.dd)) (runDefragPermitB c img eqD L γd γf key WLb) true ⊢
      dfLend d.γB md (config.backendPathOf c.dd)
        iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
          dghostVar γbe (.own qg) (bkKey d) ∗ dghostVar γlv (.own ql) false) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  apply srvDfCell_lend_crash s γbe γlv γs (config.snapDirOf c.dd)
    (runDefragPermitB c img eqD L γd γf key WLb) d md hmd _ qg ql
  intro J
  cases md <;> simp only [BMode.tagOf, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
    dfPathC, onFs_eq] at hmd ⊢
  unfold runDefragPermitB
  iintro ⟨⟨%g, %r, %ρ, #Hs, #Hw, #Hc, %hns, Hr⟩, Hp⟩
  imod bornDefrag_hook c img eqD L g γd γf key WLb r ρ d.γB J hns ⊤ (fun _ _ => CoPset.mem_full)
    $$ [$Hs $Hw $Hc Hp] with ⟨Hp, Hhook⟩
  · iExactEq Hp; rfl
  imodintro; iexists (runCellFreeB γf key r ρ)
  isplitl [Hp Hr Hhook]
  · iframe Hr
    isplitl [Hp]
    · iExactEq Hp; rfl
    iExactEq Hhook; rfl
  iintro Hr
  iexists g, r, ρ; iframe Hs Hw Hc Hr; ipureintro; exact hns

/-- The defragmentation thread can borrow the current backend after every replacement. -/
theorem bornDefrag_cell_ready [FsNoErrAll] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (s : Loc) (γbe γlv γs : GName) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    srvDfCell s γbe γlv γs (config.backendPathOf c.dd)
      (tmpCell (atCtxD L) (config.snapDirOf c.dd)) (runDefragPermitB c img eqD L γd γf key WLb) true ⊢
      srvDfReady s γbe γlv := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  apply srvDfReady_of_cell
  intro d md ql hmd
  unfold srvDfLoan
  exact bornDefrag_cell_lend c img eqD L γd γf key WLb s γbe γlv γs d md hmd sync.rfrac.half.half ql

end hook
end Perennial.EtcdGrove.etcd_dist.Skel
end
