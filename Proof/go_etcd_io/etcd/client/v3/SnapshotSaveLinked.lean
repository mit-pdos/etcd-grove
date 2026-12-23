/- Link the snapshot save method to the measured Go pipe. On a successful
save, the reader and writer agree on every byte at the boundary between calls. -/
module
public import Proof.go_etcd_io.etcd.client.v3.maintenance__save
public import Proof.io.PipeExactLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode io.PipeExact EtcdPb

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Expose the reusable Save precondition without consuming any of the
pipe's reader, writer or close resources. -/
theorem maintenance.save.wp_pipe [_root_.Perennial.io.Assumptions]
    (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (E F : GoInterface → IProp GF) (hs : 0 < size) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ defaults E F }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw); ∃ γ,
      maintenance.save.pipe pw γ T size image E ∗ ends pr pw γ T size image E F }} := by
  iintro %Φ Hpre HΦ
  iapply (wp_pipe_exact T size image E F hs) $$ Hpre
  inext
  iintro %pr %pw ⟨%γ, Hends⟩
  iapply HΦ
  iexists γ
  unfold maintenance.save.pipe ends
  icases Hends with ⟨#Hwr, Hrest⟩
  isplitl []
  · iexact Hwr
  isplitl []
  · iexact Hwr
  iexact Hrest

theorem maintenance.save.reader_agree (γ : Names) (T : IProp GF)
    (size : Nat) (image : List w8 → Prop) (E : GoInterface → IProp GF)
    (bs blob read : List w8) :
    maintenance.save.result γ T E bs blob GoInterface.nil ∗ reader γ T size image read ⊢
      writer γ T true (bs ++ blob) ∗ reader γ T size image read ∗ ⌜read = bs ++ blob⌝ := by
  unfold maintenance.save.result reader writer cursor
  iintro ⟨(⟨-, Hw, Hidle, Ht⟩ | ⟨%Hne, -⟩), Hr, #Hi, %Hok⟩
  · ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hr Hw
    iframe Hw Hidle Ht Hr Hi
    ipureintro; exact ⟨Hok, Hag⟩
  · exact absurd rfl Hne

/-- The stream may supply a known target, including its trailing digest if
one is sent. A prefix check suffices at each call to save. -/
theorem maintenance.save.wp_prefix [go_etcd_io.etcd.client.v3.Assumptions]
    (m resp pw : Loc) (γ : Names) (T : IProp GF) (target : List w8)
    (E : GoInterface → IProp GF) (c : SnapshotRespC) (bs : List w8) (started : Bool)
    (hp : bs ++ c.blob <+: target) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      snapshotRespOwnC resp c ∗ maintenance.save.pipe pw γ T target.length (· = target) E ∗
      writer γ T started bs }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"save")) (Val #resp)) (Val #pw))
  {{ (err : GoInterface), RET #err; snapshotRespOwnC resp c ∗
      maintenance.save.result γ T E bs c.blob err }} := by
  apply maintenance.save.wp_proof
  refine ⟨hp.length_le, ?_⟩
  intro he
  obtain ⟨xs, rfl⟩ := hp
  simp at he
  simp [he]

end Perennial.EtcdGrove
end
