/- Extend the read-only error map locally for a bare syscall.Errno. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ErrMapKey
public import Proof.errors.StorageError
public import Proof.errors.PathErrnoTree

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.v3rpc
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs

def storageKey [GooseExts] [GoGlobalContext] (e : GoInterface) : Prop :=
  errKeyOk e ∨ ∃ n : w64, e = interface.mkOk syscall.Errno.ty #n

@[instance_reducible] def storageKeys [GooseExts] [GoGlobalContext] : MapKeys GoInterface :=
  ⟨storageKey⟩

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]
variable [bc_sem : _root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions]
variable [impl_sem : google_golang_org.protobuf.internal.impl.Assumptions]
variable [syscall.Assumptions]

theorem errno_ne_de : syscall.Errno.ty ≠ _root_.Perennial.context.deadlineExceededError.ty := by
  rw [← errno_ty_eq]
  unfold _root_.Perennial.context.deadlineExceededError.ty
  intro h; cases h

theorem errno_ne_ic : syscall.Errno.ty ≠ _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty := by
  rw [← errno_ty_eq]
  unfold _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty
  intro h; cases h

theorem errno_ne_utf : syscall.Errno.ty ≠ google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty := by
  rw [← errno_ty_eq]
  unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
  intro h; cases h

theorem wp_storageKey_eq (k k' : GoInterface) (hk : storageKey k) (hk' : storageKey k')
    (s : Stuckness) (E : CoPset) (Φ : val → IProp GF) :
    Φ #(decide (k = k')) ⊢
      WP (App (Val (GoInstruction (GoOp GoEquals go.error))) (Val (PairV #k #k'))) @ s; E
        {{ Φ }} := by
  rcases hk with h | ⟨e, rfl⟩ <;> rcases hk' with h' | ⟨e', rfl⟩
  · exact wp_errKey_eq k k' h h' s E Φ
  · rcases h with rfl | ⟨t, l, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl
    · exact wp_eq_nil_ok _ _ s E Φ
    · exact wp_eq_ty_ne _ _ _ _ (errno_ne_ptr t).symm s E Φ
    · exact wp_eq_ty_ne _ _ _ _ errno_ne_de.symm s E Φ
    · exact wp_eq_ty_ne _ _ _ _ errno_ne_ic.symm s E Φ
    · exact wp_eq_ty_ne _ _ _ _ errno_ne_utf.symm s E Φ
  · rcases h' with rfl | ⟨t, l, rfl⟩ | rfl | ⟨c, rfl⟩ | rfl
    · exact wp_eq_ok_nil _ _ s E Φ
    · exact wp_eq_ty_ne _ _ _ _ (errno_ne_ptr t) s E Φ
    · exact wp_eq_ty_ne _ _ _ _ errno_ne_de s E Φ
    · exact wp_eq_ty_ne _ _ _ _ errno_ne_ic s E Φ
    · exact wp_eq_ty_ne _ _ _ _ errno_ne_utf s E Φ
  · exact wp_eq_same syscall.Errno.ty GoGlobalContext.intoVal_inj_w64 e e' s E Φ

attribute [local instance 1100] storageKeys in
theorem safeMapKey_storage (k : GoInterface) (hk : storageKey k) :
    SafeMapKey (GF := GF) go.error k where
  key_ok := hk
  wp_check_key s E Φ := by
    rcases hk with h | ⟨e, rfl⟩
    · exact (safeMapKey_errKeys (GF := GF) k h).wp_check_key s E Φ
    · iintro HΦ; wp_auto; iapply HΦ
  wp_go_eq_map_key k' hk' s E Φ := wp_storageKey_eq k k' hk hk' s E Φ

attribute [local instance 1100] errKeys in
theorem wp_storageMap_lookup (mp : Loc) (M : GMap GoInterface GoInterface) (k : GoInterface)
    (hk : storageKey k) :
    {{ (mp ↦$□ M : IProp GF) }}
      (App (App (Val (map.lookup2 go.error go.error)) (Val #mp)) (Val #k))
    {{ RET (PairV #((M !! k).getD (zero_val GoInterface)) #(decide ((M !! k).isSome)));
      True }} := by
  iintro %Φ #Hm HΦ
  ihave Hm' := ownMap_keys_mono (GF := GF) (V := GoInterface) errKeys
    storageKeys (fun _ h => Or.inl h) mp DFrac.discard M $$ Hm
  letI := storageKeys
  haveI := safeMapKey_storage (GF := GF) k hk
  wp_apply (wp_map_lookup2 go.error go.error mp M k DFrac.discard) $$ Hm' as -
  iapply HΦ; itrivial

end Perennial.EtcdGrove.v3rpc
end
