/- One-way activation of the member at server publication. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHookMember

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section member
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (c : DataNU) (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf key : GName) (WLb : Nat → IProp GF)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J : Ino)

variable (img : GooseLocalGS GF → w64 → Data → IProp GF)

theorem dataRepB_narrow :
    dghostVar (gqOf g.γv) DFrac.discard (some key) ∗ dataRepB c eqD L g γd γf WLb ⊢
      dataRepB c eqD L g γd γf WLb (defrag := some key) := by
  unfold dataRepB
  iintro ⟨#Hpublished, %d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv, Htr, Hb⟩
  isimp only [bornTakeRowB] at Htr
  icases Htr with ⟨Htr, Hmark⟩
  ihave %he : ⌜ph.mode = some key⌝ $$ [Hmark]
  · cases hm : ph.mode <;> isimp only [hm, bornMarkB] at Hmark
    · iapply dghostVar_agree (gqOf g.γv) _ _ _ _ $$ Hmark Hpublished
    iapply dghostVar_agree (gqOf g.γv) _ _ _ _ $$ Hmark Hpublished
  iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n; iframe Hn Hpf
  iexists ph; iframe Hv
  isimp only [bornModeB, he] at Hb
  isimp only [bornModeB, bornTakeRowB]
  iframe Hb Htr
  ipureintro; exact he

theorem dataRepB_widen :
    dghostVar (gqOf g.γv) DFrac.discard (some key) ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) ⊢
      dataRepB c eqD L g γd γf WLb := by
  unfold dataRepB
  iintro ⟨#Hpublished, %d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv, Htr, Hb⟩
  isimp only [bornTakeRowB] at Htr
  icases Htr with ⟨Htr, %he⟩
  iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n; iframe Hn Hpf
  iexists ph; iframe Hv
  isimp only [bornModeB, bornTakeRowB, he, bornMarkB]
  iframe Htr Hpublished
  iExactEq Hb; rfl

/-- After publication all later openings of the original invariant
must find an enabled writer at the published key. -/
theorem dataStoreB_narrow :
    dghostVar (gqOf g.γv) DFrac.discard (some key) ∗ dataStoreB c img eqD L g γd γf WLb ⊢
      dataStoreB c img eqD L g γd γf WLb (defrag := some key) := by
  unfold dataStoreB
  iintro ⟨#Hp, #Hi, Hrest⟩
  iframe Hrest
  iapply inv_iff $$ Hi
  inext; imodintro
  isplit
  · iintro (H | H)
    · ileft; iapply dataRepB_narrow c eqD L g γd γf key WLb $$ [$Hp $H]
    iright; iexact H
  iintro (H | H)
  · ileft; iapply dataRepB_widen c eqD L g γd γf key WLb $$ [$Hp $H]
  iright; iexact H

/-- Enable the running member at publication. The crash theorem retains
the original invariant. The server gets an equivalent, specialized view. -/
theorem dataStoreB_activate [∀ j, Timeless (WLb j)] (u : Nat) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ)) ∗ runPermitB γf -∗
      |NC={⊤}=> ∃ k : GName, dataStoreB c img eqD L g γd γf WLb (defrag := some k) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ) (some k)) ∗
        runCellFreeB γf k r ρ := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hs, Hv, Hpermit⟩ Hnc
  ihave #Hstore := Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -⟩
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hrep, Hclose⟩
  imod dataRepB_open_view c eqD L g γf WLb none none u r false (some ρ) γd none
    $$ [$Hv $Hrep] with ⟨Hv, Hgate, Hrep⟩
  isimp only [bornGateB, bornMarkB] at Hgate
  imod ghostVar_alloc (GF := GF) (BornPh.ren 0).writer with ⟨%k, Hkey⟩
  icases (ghostVar_split_half k 1 (BornPh.ren 0).writer).1 $$ Hkey with ⟨Hk1, Hk2⟩
  imod dghostVar_update (some k) (gqOf g.γv) none $$ Hgate with Hgate
  imod dghostVar_persist (gqOf g.γv) 1 (some k) $$ Hgate with #Hpublished
  imod dataRepB_publish c eqD L g γd γf k WLb r ρ none none u (.ren 0)
    $$ [$Hv Hk1 Hk2 $Hpermit $Hrep] with ⟨Hv, Hfree, Hrep⟩
  · iunfold runKeyB; iframe Hk1 Hk2
  imod dataRepB_close_view c eqD L g γf WLb none none u r false (some ρ) γd (some k)
    $$ [$Hv $Hrep] with ⟨Hv, Hrep⟩
  · isimp only [bornGateB]; iempintro
  imod Hclose $$ [Hrep] with -
  · inext; iapply dataRepB_widen c eqD L g γd γf k WLb $$ [$Hpublished $Hrep]
  imodintro; iframe Hnc
  iexists k; iframe Hfree
  isplitr [Hv]
  · iapply dataStoreB_narrow c eqD L g γd γf k WLb img $$ [$Hpublished $Hstore]
  iExactEq Hv; rfl

end member
end Perennial.EtcdGrove.etcd_dist.Skel
