/- Saving one snapshot response. The method forwards Blob to PipeWriter.Write,
discards the count and returns the write error. -/
module

public import Proof.go_etcd_io.etcd.client.v3.InvMaintenance
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse
public import Proof.io.PipeExact

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb
open io.PipeExact
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

def maintenance.save.pipe (pw : Loc) (γ : Names) (T : IProp GF)
    (size : Nat) (image : List w8 → Prop) (E : GoInterface → IProp GF) : IProp GF :=
  io.writerOkLeIf ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩
    size (writer γ T) (broken γ T) E (fun bs => bs.length = size → image bs)

/-- A failed Write may have transferred a prefix or the entire chunk. -/
def maintenance.save.result (γ : Names) (T : IProp GF) (E : GoInterface → IProp GF)
    (bs blob : List w8) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ writer γ T true (bs ++ blob)) ∨
    (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil err ∗ E err ∗
      ∃ k : Nat, ⌜k ≤ blob.length⌝ ∗ writer γ T true (bs ++ blob.take k)))

theorem maintenance.save.wp_blob (m resp pw : Loc) (γ : Names) (T : IProp GF)
    (size : Nat) (image : List w8 → Prop) (E : GoInterface → IProp GF)
    (p : GoSlice) (df dq : DFrac) (bs blob : List w8) (started : Bool)
    (hok : offered size image (bs ++ blob)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      resp.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦{df} p ∗ p ↦*{dq} blob ∗
      maintenance.save.pipe pw γ T size image E ∗ writer γ T started bs }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"save")) (Val #resp)) (Val #pw))
  {{ (err : GoInterface), RET #err;
      resp.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦{df} p ∗ p ↦*{dq} blob ∗
      maintenance.save.result γ T E bs blob err }} := by
  wp_start as ⟨Hfield, Hblob, Hpipe, Hwriter⟩
  iunfold maintenance.save.pipe at Hpipe
  wp_auto
  iunfold io.writerOkLeIf at Hpipe
  have hL : bs.length + blob.length ≤ size ∧
      ((bs ++ blob).length = size → image (bs ++ blob)) :=
    ⟨by rw [← List.length_append]; exact hok.1, hok.2⟩
  wp_apply Hpipe $$ %p %dq %blob %bs %started %hL [$Hblob $Hwriter] as %n %err ⟨Hblob, Hout⟩
  icases Hout with (⟨%Hok, Hwriter⟩ | ⟨%Hne, Hfmt, He, Hwr⟩)
  · obtain ⟨rfl, -⟩ := Hok
    wp_auto
    iapply HΦ
    iframe Hfield Hblob
    unfold maintenance.save.result
    ileft
    iframe Hwriter
    ipureintro; rfl
  · obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hfield Hblob
    unfold maintenance.save.result
    iright
    iframe Hfmt He
    isplitl []
    · ipureintro; exact Hne
    icases Hwr with (⟨-, Hbroken⟩ | ⟨-, Hw⟩)
    · iunfold broken at Hbroken
      icases Hbroken with ⟨%k, %Hk, Hw⟩
      iexists k
      iframe Hw
      ipureintro; exact Nat.le_of_lt Hk
    · iexists blob.length
      rw [List.take_length]
      iframe Hw
      ipureintro; exact Nat.le_refl _

instance maintenance.save.pipe_persistent (pw : Loc) (γ : Names) (T : IProp GF)
    (size : Nat) (image : List w8 → Prop) (E : GoInterface → IProp GF) :
    Persistent (maintenance.save.pipe pw γ T size image E) := by
  unfold maintenance.save.pipe; infer_instance

/-- A response as returned by the protobuf decoder. Save does not mutate it.
A nil result advances the writer by exactly the decoded Blob. -/
theorem maintenance.save.wp_proof (m resp pw : Loc) (γ : Names) (T : IProp GF)
    (size : Nat) (image : List w8 → Prop) (E : GoInterface → IProp GF)
    (c : SnapshotRespC) (bs : List w8) (started : Bool)
    (hok : offered size image (bs ++ c.blob)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      snapshotRespOwnC resp c ∗ maintenance.save.pipe pw γ T size image E ∗ writer γ T started bs }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"save")) (Val #resp)) (Val #pw))
  {{ (err : GoInterface), RET #err; snapshotRespOwnC resp c ∗
      maintenance.save.result γ T E bs c.blob err }} := by
  unfold snapshotRespOwnC snapshotRespOwnP
  iintro %Φ ⟨#Hpkg, ⟨%sc, %ph, %v, Hv, %Hmeta, Hhdr, ⟨%db, Hbl⟩, Huf⟩, #Hpipe, Hw⟩ HΦ
  icases typedPointsto_not_null_dup _ _ _ $$ Hv with ⟨Hv, %Hnn⟩
  rcases v with ⟨st, ph', rem, bl, ver, us, cached⟩
  simp only at Hmeta
  iStructNamed Hv
  iapply (maintenance.save.wp_blob m resp pw γ T size image E bl (DFrac.own 1) db bs c.blob started hok)
    $$ [$Hpkg $Blob $Hbl $Hpipe $Hw]
  inext
  iintro %err ⟨Blob, Hbl, Hresult⟩
  iapply HΦ
  iframe Hresult
  iexists sc, ph, (etcdserverpb.SnapshotResponse.mk st ph' rem bl ver us cached)
  isplitl [state Header RemainingBytes Blob Version unknownFields sizeCache]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  simp only
  iframe Hhdr Huf
  isplitl []
  · ipureintro; exact Hmeta
  iexists db; iexact Hbl

/-- The same call on a response already frozen by the transport. -/
theorem maintenance.save.wp_ro (m resp pw : Loc) (γ : Names) (T : IProp GF)
    (size : Nat) (image : List w8 → Prop) (E : GoInterface → IProp GF)
    (c : SnapshotRespC) (bs : List w8) (started : Bool)
    (hok : offered size image (bs ++ c.blob)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      snapshotRespRoC resp c ∗ maintenance.save.pipe pw γ T size image E ∗ writer γ T started bs }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"save")) (Val #resp)) (Val #pw))
  {{ (err : GoInterface), RET #err; maintenance.save.result γ T E bs c.blob err }} := by
  iintro %Φ ⟨#Hpkg, #Hresp, #Hpipe, Hw⟩ HΦ
  iunfold snapshotRespRoC at Hresp
  icases Hresp with ⟨-, #Hs, -⟩
  iunfold snapshotRespSubs at Hs
  icases Hs with ⟨%ph, %bl, -, -, #Hfield, #Hbl, -⟩
  iapply (maintenance.save.wp_blob m resp pw γ T size image E bl DFrac.discard DFrac.discard
    bs c.blob started hok) $$ [$Hpkg $Hfield $Hbl $Hpipe $Hw]
  inext
  iintro %err ⟨-, -, Hresult⟩
  iapply HΦ; iexact Hresult

end Perennial.EtcdGrove
end
