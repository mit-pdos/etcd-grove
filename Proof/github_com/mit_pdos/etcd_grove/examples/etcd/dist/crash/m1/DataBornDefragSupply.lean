/- Keep the temporary cell outside the snapshot selected during boot. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

section selTake
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

def bootDf (L : GooseLocalGS GF) (γf : GName) (dd : GoString) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(runPermitB γf ∗ tmpCell (atCtxD L) (config.snapDirOf dd))

theorem bornRestartTake_sel_ticket (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js i0 : Ino) (γo γc ρ : GName) (r : Option Nat) (D0 : backend.Data) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (j : w64) (hj : uint.nat (metaIdx D0) < uint.nat j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) -∗
      onFs (nameAtFQJ (child sd go!"db") srvRowShare i0 js) -∗
      (SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j) -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗
      |NC={⊤}=>
        tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i0 js) ∗
        monoNatLbOwn γf (uint.nat (metaIdx D0)) ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        ∃ (Dj : Data) (js' isrc : Ino),
          ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) false (some ρ)) ∗
          imgPinB g j Dj ∗ ghostMapElem g.γT j DFrac.discard Dj ∗ □ img L j Dj ∗ snapSaved c.γsd j ∗
          storage.snapHeldQ (snap.snapDBPath (config.snapDirOf c.dd) j) (1 : Qp).half js'
            (fun i' => iprop(⌜i' = isrc⌝)) iprop(True) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv Hname Htk Hlc1 HlcPin Hlc2 Hlc3 Hnc
  imod bornROpen_runName_closed_sel_ticket c img eqD L g γd γf WLb js i0 γo γc ρ r (some D0) D0 sd htrans
    $$ Hs Hcl Hv Hpv Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Htmp, Hname, #Hfl, #Hdir, Hv⟩
  · iright; iframe Hname; ipureintro; simp
  imod bornRun_tkSaved_sel c img eqD L g γd γf WLb (uint.nat (metaIdx D0)) (γo, i0, r, γc) (some ρ) j hj
    $$ Hs Hv Htk Hnc with ⟨Hnc, Hv, #Hsv⟩
  imod bornTakeAtCeiling c img eqD L γd γf WLb g (uint.nat (metaIdx D0)) (γo, i0, r, γc) j hj (some ρ)
    $$ Hlc2 Hlc3 Hs Hv Hsv Hnc with ⟨Hnc, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #Himg, Hheld⟩
  imodintro
  iframe Hnc Htmp Hname Hfl Hdir
  iexists Dj, js', isrc
  iframe Hv Hip Hlit Himg Hsv Hheld

end selTake
end Perennial.EtcdGrove.etcd_dist.Skel
