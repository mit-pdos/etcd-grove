/- Lean-first. Durable image pins during a live receive (I-S). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem recv_pin_mask : (↑dataHNB : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataBN_dataHNB q ⟨hn, hq⟩⟩

/-- I-S. Register a new certificate without reading old certificates.
Only the fresh key and map authority must be available now. -/
theorem recv_pin_add (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (γf : GName) (WLb : Nat → IProp GF) (g : DataGB) (j : w64) (V : backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ □ img L j V -∗ |={⊤ \ ↑dataBN}=> imgPinB g j V := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hhand #Himg
  iunfold dataHandB at Hhand
  icases Hhand with ⟨-, #Hinv⟩
  imod inv_acc recv_pin_mask $$ Hinv with ⟨Hb, Hclose⟩
  iunfold dataHBB at Hb
  icases Hb with ⟨Hreg, Hother⟩
  iunfold Robust.dataReg at Hreg
  icases Hreg with ⟨%n, %M, >%hn, >Ha, Hm⟩
  imod ghost_map_insert_persist n (j, V) (hn n (Nat.le_refl n)) $$ Ha with ⟨Ha, #Hk⟩
  imod Hclose $$ [Ha Hm Hother] with -
  · inext
    iunfold dataHBB
    iframe Hother
    iunfold Robust.dataReg
    iexists n + 1, <[n := (j, V)]> M
    iframe Ha
    isplitr
    · ipureintro
      intro i hi
      rw [GMap.lookup_insert_ne _ _ (by omega)]
      exact hn i (by omega)
    iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (v : w64 × backend.Data) => imgHB img L v)
      (hn n (Nat.le_refl n))).2
    iframe Hm
    iunfold imgHB; iexact Himg
  imodintro
  iunfold imgPinB
  iright
  iunfold Robust.dataPinK
  iexists n; iexact Hk

/-- I-S. When an install has taken the file, its saved image pin
still names the certificate in this live generation. -/
theorem recv_pin_read (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (γf : GName) (WLb : Nat → IProp GF) (g : DataGB) (j : w64) (V : backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ imgPinB g j V -∗ £ 1 -∗ |={⊤ \ ↑dataBN}=> □ img L j V := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hhand #Hp Hlc
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨-, -, -, %R, %M, -, #Hm, -, #Hx⟩
  imod inv_acc recv_pin_mask $$ Hinv with ⟨Hb, Hclose⟩
  imod (lc_fupd_elim_later (P := dataHBB c img L γf WLb g)) $$ Hlc Hb with Hb
  iunfold dataHBB at Hb
  icases Hb with ⟨Hreg, Hother⟩
  icases imgPinB_read img L g j V $$ [Hreg] with ⟨Hrd, #Himg⟩
  · iframe Hp
    iunfold imgRdB
    iframe Hreg
    iintro !>
    iexists M
    iframe Hm Hx
  iunfold imgRdB at Hrd
  icases Hrd with ⟨Hreg, -⟩
  imod Hclose $$ [Hreg Hother] with -
  · inext
    iunfold dataHBB
    iframe Hreg Hother
  imodintro; iexact Himg

end Perennial.EtcdGrove.etcd_dist.Skel
