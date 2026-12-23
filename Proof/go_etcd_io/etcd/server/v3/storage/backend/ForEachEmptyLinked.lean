/-
An empty bucket has no visitor obligations in batchTxBuffered.UnsafeForEach.
Used for MembersRemoved during single-member trimming.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeForEach

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- No entry can witness the callback precondition or an error index.
The locked session is returned unchanged, for an arbitrary visitor. -/
theorem backend.batchTxBuffered.UnsafeForEach.wp_empty
    (hFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (c : Bool) (bk : GoInterface) (bi : BucketInfo) (fn : GoFunc)
    (he : bktEnts (bktOf st.S bi.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi }}
      (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeForEach"))
        (Val #bk)) (Val #fn))
    {{ RET #GoInterface.nil; batchLocked γ P b st c }} := by
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, #Hbk⟩ HΦ
  wp_apply (hFE γ P W Pk Pr b t st c bk bi fn (fun _ => iprop(True)) (fun _ _ => iprop(False)))
    $$ [$Hb $Ht $Hl $Hbk] as %err ⟨Hl, Hr⟩
  · isplitr
    · ipureintro; trivial
    iintro !> %G %i %e %k %v %Hi
    simp [he] at Hi
  icases Hr with (⟨%Herr, -⟩ | ⟨%i, %Hi, -⟩)
  · subst err
    iapply HΦ
    iexact Hl
  · simp [he] at Hi

end Perennial.EtcdGrove
