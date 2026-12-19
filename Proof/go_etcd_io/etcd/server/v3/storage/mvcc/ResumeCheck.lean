/- The first call of compactLockfree, while the restore resources are still
available. The caller may then move them into the writer invariant. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreRecs
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__checkPrevCompactionCompleted
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__compactLockfree

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc
open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Use only the backend field, reader token and records from `restoreDone`.
Return the entire package for the existing restore handoff. -/
theorem restoreDone_check
    (h : store.checkPrevCompactionCompleted.spec (GF := GF) (hG := hG))
    (s : Loc) (b : GoInterface) (ti : Loc) (q : Qp) (db di dc : DFrac) (L : Log)
    (ents : List KvEnt) (r : CmpRecs) (RT NC RevQ : IProp GF) (View : Qp → Bucket → IProp GF)
    (hr : r.resumes = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
       keyCleanReadR b View RT NC r ∗ restoreDone s b ti q db di dc L ents r RT NC RevQ }}
      (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"checkPrevCompactionCompleted")) (Val #()))
    {{ RET #false; restoreDone s b ti q db di dc L ents r RT NC RevQ }} := by
  iintro %Φ ⟨#Hpkg, #Hreader, HD⟩ HΦ
  iunfold restoreDone at HD
  icases HD with ⟨Hrt, Hnc, Hreceipt, HQ, Hcur, Hcm, Hfb, Hidx, Hcost⟩
  ihave #Hread := keyCleanReadR_resume b View RT NC r hr $$ Hreader
  wp_apply (h.2 s b db r iprop(RT ∗ NC) hr) $$ [$Hfb $Hrt $Hnc] as %v ⟨Hfb, ⟨Hrt, Hnc⟩, %Hv⟩
  · iframe #
  subst v
  iapply HΦ
  iunfold restoreDone
  iframe

/-- Give `compactLockfree` the backend field and the token for its first
check, reserving the remaining restore resources for the writer handoff. -/
theorem restoreDone_entry
    (s : Loc) (b : GoInterface) (ti : Loc) (q : Qp) (db di dc : DFrac) (L : Log)
    (ents : List KvEnt) (r : CmpRecs) (RT NC RevQ : IProp GF) (View : Qp → Bucket → IProp GF)
    (hr : r.resumes = true) (W : IProp GF) :
    keyCleanReadR b View RT NC r ∗ restoreDone s b ti q db di dc L ents r RT NC RevQ ∗
      (restoreDone s b ti q db di dc L ents r RT NC RevQ -∗ |={⊤}=> W) ⊢ resumeEntry s W := by
  iintro ⟨#Hreader, HD, HK⟩
  iunfold restoreDone at HD
  icases HD with ⟨Hrt, Hnc, Hreceipt, HQ, Hcur, Hcm, Hfb, Hidx, Hcost⟩
  ihave #Hread := keyCleanReadR_resume b View RT NC r hr $$ Hreader
  iunfold resumeEntry
  iexists b, db, r, iprop(RT ∗ NC)
  isplitr; · ipureintro; exact hr
  iframe Hread Hfb Hrt Hnc
  iintro Hfb ⟨Hrt, Hnc⟩
  iapply HK
  iunfold restoreDone
  iframe

end Perennial.EtcdGrove.mvcc
