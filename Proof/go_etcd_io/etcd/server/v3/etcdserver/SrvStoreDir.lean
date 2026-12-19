/- A snapshot can be selected before the server's backend write lock.
Keep a persistent fact about the directory while defrag owns the file. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace SrvStore

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- The stable directory identity for a live snapshot. No claim on the
database name or current file survives in this fact. -/
def snapDirPin (dd : GoString) (J : Ino) : IProp GF :=
  iprop(∃ R : Roots, osSharedInv (L := hG.goose_localGS) R ∗
    osPathS (L := hG.goose_localGS) R (config.snapDirOf dd) DFrac.discard J)

/-- Extract the directory before handing the database path to the defrag cell. -/
theorem snapDirPin_of_path (dd : GoString) (γB : BNames) (J : Ino) :
    bPathQ (GF := GF) γB.db (config.backendPathOf dd) srvRowShare J ={⊤}=∗
      bPathQ γB.db (config.backendPathOf dd) srvRowShare J ∗ □ snapDirPin dd J := by
  iintro Hpath
  cases hcf : theFs GF with
  | none =>
    isimp only [bPathQ, onFs_none hcf] at Hpath
    iexfalso; iexact Hpath
  | some cf =>
    haveI : FsNoErrAll := by
      have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
        cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
      have hh := cf.ne
      rw [hS] at hh
      exact hh
    isimp only [bPathQ, onFs_eq, nameAtFQJ] at Hpath
    icases Hpath with ⟨%i, Hi, %R, %d, %b, %dq, %qc, %h, %hp, #Hos, #Hsh, Hpd, Hcp, Hnm⟩
    have he : child (config.snapDirOf dd) go!"db" = child d b := hp.1
    obtain ⟨rfl, rfl⟩ := snapCrash.child_inj hp.2.1 (by decide) he.symm
    imod osPathS_persist (L := hG.goose_localGS) R (config.snapDirOf dd) dq J $$ Hpd with #Hp
    imodintro
    isplitl [Hcp Hnm Hi]
    · isimp only [bPathQ, onFs_eq, nameAtFQJ]
      iexists i
      iframe Hi
      iexists R, config.snapDirOf dd, go!"db", DFrac.discard, qc, h
      iframe Hos Hsh Hp Hcp Hnm
      ipureintro; exact hp
    iunfold snapDirPin
    iintro !>
    iexists R
    iframe Hsh Hp

/-- Live take before the server acquires its write lock. The open
backend's ticket identifies the run. Only the directory is pinned. -/
abbrev takePinned (S : SrvStore GF) (c0 : Nat) : Prop :=
  ∀ (γB : BNames) (i J : Ino) (ai j : w64), uint.nat ai < uint.nat j → c0 < uint.nat j →
    ⊢ £ 1 -∗ £ 1 -∗ S.Tk γB i J ai -∗ snapSaved S.γsd j -∗ □ snapDirPin S.dd J -∗
      |NC={⊤}=> ∃ (Dj : Data) (js isrc : Ino), S.Tkn i J j Dj ∗ □ S.img j Dj ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf S.dd) j) (1 : Qp).half js
          (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)

/-- Compatibility for callers still carrying the path. -/
theorem take_of_pinned (S : SrvStore GF) (c0 : Nat) (ht : takePinned S c0) :
    SrvStore.take.law S c0 := by
  intro γB i J ai j haj hc
  iintro Hlc Hlc2 Htk #Hsv Hpath Hnc
  imod snapDirPin_of_path S.dd γB J $$ Hpath with ⟨Hpath, #Hdir⟩
  imod ht γB i J ai j haj hc $$ Hlc Hlc2 Htk Hsv Hdir Hnc with ⟨Hnc, Hpost⟩
  imodintro
  iframe Hnc Hpath Hpost

end SrvStore
end EtcdGrove
end Perennial
end
