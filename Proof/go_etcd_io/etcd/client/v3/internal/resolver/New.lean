/-
Proof of `Spec/go_etcd_io/etcd/client/v3/internal/resolver/New.lean`, over the translated code
(prove-grpc3, 2026-11-21; until then a trust-boundary axiom, item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.New
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.resolver.Assumptions]
variable [manual_sem : google_golang_org.grpc.resolver.manual.Assumptions]

/-- (prove-grpc3, 2026-11-21: until then a trust-boundary axiom) `New(eps...)` is
`&ManualResolver{Resolver: manual.NewBuilderWithScheme(Schema), endpoints: append([]string(nil), eps...)}`
(etcd-io/etcd#22328: a copy of `eps`): the manual resolver's fields are fresh, its mutex gets the lock
invariant, its `cc` (`nil`) is split between the invariant and `etcdResolverOwn`, its `CloseCallback`
persisted for `etcdResolverCloser`; (pr-nocrash/etcd-22328) the resolver's own two mutexes, zero, become
an `RWMutex` guard and a `Mutex` (invariants `True`), its `balancerName` is `""`. -/
theorem resolver.New.wp_proof : resolver.New.spec (GF := GF) (hG := hG) := by
  intro sl eps
  wp_start as #Hsl
  wp_auto
  wp_func_call
  simp only [go_etcd_io.etcd.client.v3.internal.resolver.Schema]
  wp_auto
  simp only [recv_eq_func_mk]
  iapply wp_fupd
  wp_auto
  ihave Hnil := ownSlice_nil (V := GoString) (GF := GF) DFrac.discard
  ihave Hncap := ownSliceCap_nil (V := GoString) (GF := GF)
  wp_apply (wp_slice_append_persistent (V := GoString) slice.nil [] sl eps DFrac.discard)
    $$ [$Hnil $Hncap $Hsl] as %sl' ⟨#Hsl', -, -⟩
  rw [List.nil_append]
  try wp_auto
  rename_i res0 mr
  irename : (mr ↦ (_ : google_golang_org.grpc.resolver.manual.Resolver) : IProp GF) => Hm
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hrnn⟩
  iStructNamed Hm
  irename mu => Hmmu
  iStructNamed «$r0»
  icases (typedPointsto_half_split _ _ 1).1 $$ cc with ⟨cc1, cc2⟩
  icases (typedPointsto_half_split _ _ 1).1 $$ Resolver with ⟨R1, R2⟩
  imod sync.init_Mutex (manualResolverLockInv mr) ⊤
    (mr.[google_golang_org.grpc.resolver.manual.Resolver, go!"mu"]) $$ Hmmu [cc2 lastSeenState] with #Hmu
  · inext
    iunfold manualResolverLockInv
    iexists _, _
    iframe cc2 lastSeenState
  imod sync.init_Mutex iprop(True) ⊤ _ $$ publishMu [] with #Hpmu
  · inext; itrivial
  imod sync.init_RWMutex (fun _ => iprop(True)) (E := ⊤) _ $$ [] mu with Htoks
  · inext; itrivial
  obtain ⟨n, hn⟩ : ∃ n, Int.toNat sync.rwmutex.actualMaxReaders = n + 1 :=
    ⟨Int.toNat sync.rwmutex.actualMaxReaders - 1, by have := sync.actualMaxReaders_ge_2; omega⟩
  rw [hn]
  simp only [List.replicate]
  icases Htoks with ⟨Htok, -⟩
  ihave #Hguard := sync.ownRWMutex_isRWMutexGuard _ _ $$ Htok
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; exact Hrnn
  isplitl [R1 endpoints serviceConfig cc1 endpointGeneration balancerName leader leaderHintID]
  · iunfold etcdResolverOwn
    iexists mr, sl', _, _, _
    iframe R1 endpoints serviceConfig cc1 Hsl' Hmu Hpmu Hguard endpointGeneration balancerName leader
      leaderHintID
    ipureintro; exact Hrnn
  iunfold etcdResolverCloser
  iexists mr, _
  iframe R2 CloseCallback
  iintro !> %Φ' HΦ'
  wp_auto
  iexact HΦ'

end proof

end EtcdGrove
end Perennial
