/-
**The client's retry interceptor** (unit P3a, 2026-10-14): the vocabulary of the proofs of
`retry_interceptor.go`'s `unaryClientInterceptor` and its helpers (`retry.go`'s
`isSafeRetry*`), below the contract the interceptor meets (`etcdInterceptorOk`,
`InvKVConn.lean`). Lean-first (no Rocq counterpart); the design: `notes/decisions.md`, "The retry
interceptor proved: the gRPC boundary below it".

**The options** (`*options`: `retryPolicy`, `max`, `backoffFunc`, `retryAuth`): read-only once
built (`retryOptsAt o`), their backoff function one that returns (`optionsOk`, `backoffOk`:
`waitRetryBackoff` calls it). The interceptor's own options are built at
`unaryClientInterceptor` from `defaultOptions` (a package fact) by the dial's `retryOption`s
(`optApplyOk`: any write of the options keeping `optionsOk`: `withMax`'s, `withBackoff`'s); a
call's by the call's `retryOption`s (`retryApplyOk`, `InvKVConn.lean`: they write only
`retryPolicy`).

**The client** (`retryClientOk c`): what the interceptor reads of the `*Client` `c`: its logger
(`isClientLogger`), its `Token` and `authTokenBundle` (fixed since `clientv3.New`, which sets the
bundle whenever it sets a token: an assumption about the unverified constructor, as
`clientKVAt`'s), and what the axiomatized `getToken` (the auth client) and `Endpoints` (a read under
`epMu`) need of it.

**Errors** (`clientErrOk err`): `nil`, or a client error (`clientErr`) grpc's `status` accepts
(`statusErrOk`): what every error the interceptor sees or returns is.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.InvClient
public import Perennial.Proof.sync.RWMutexThreads

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk statusErrOk_nil backoffOk errCellOk errCellOk_nil)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **An error the client's retry path handles** (persistent): `nil`, or a client error
(`clientErr`) that grpc's `status` accepts (`statusErrOk`) and that is no caller's `errors.New`
value (`errCellOk`, D37). -/
def clientErrOk (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil → clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err)

instance clientErrOk_persistent (err : GoInterface) : Persistent (clientErrOk (GF := GF) err) := by
  unfold clientErrOk; infer_instance

theorem clientErrOk_nil : ⊢ clientErrOk (GF := GF) GoInterface.nil := by
  unfold clientErrOk
  isplitl
  · ipureintro; intro h; exact absurd rfl h
  · isplitl
    · iapply statusErrOk_nil
    · iapply errCellOk_nil

theorem backoffOkT_of (bf : GoFunc) : backoffOk (GF := GF) bf ⊢ backoffOkT bf := by
  iintro #H
  unfold backoffOkT
  iintro !> %a %Φ Htok HΦ
  iunfold backoffOk at H
  iapply H
  inext
  iintro %d
  iapply HΦ $$ Htok

/-- **The `*options` `o`, read-only** (persistent), with `optionsOk`. -/
def retryOptsAt (o : Loc) : IProp GF :=
  iprop(∃ ov : go_etcd_io.etcd.client.v3.options, o ↦□ ov ∗ optionsOk ov)

instance retryOptsAt_persistent (o : Loc) : Persistent (retryOptsAt (GF := GF) o) := by
  unfold retryOptsAt; infer_instance

/-- **A `retryOption`'s closure `f`, keeping the retry policy** (persistent; 2026-10-21, D29): as
`optApplyOk`, and with `kp`, the retry policy kept (the dial's `withMax`, `withBackoff`; not a
call's, which may set it). With `mx = some m` (#101 item 7, 2026-12-21: the retry bound tracked to the
stream interceptor, `withMax(0)`), the bound `max` set to `n` (`m = some n`: `withMax n`) or kept
(`m = none`: `withBackoff`); `mx = none` says nothing of it. -/
def optApplyKeep (f : GoFunc) (kp : Bool := false) (mx : Option (Option w64) := none) : IProp GF :=
  iprop(□ ∀ (o : Loc) (ov : go_etcd_io.etcd.client.v3.options),
    {{ o ↦ ov ∗ optionsOk ov }}
      (App (Val #f) (Val #o))
    {{ RET #(); ∃ ov' : go_etcd_io.etcd.client.v3.options, o ↦ ov' ∗ optionsOk ov' ∗
        ⌜(kp = true → ov'.retryPolicy' = ov.retryPolicy') ∧
          (∀ m, mx = some m → ov'.max' = m.getD ov.max')⌝ }})

/-- **The retry bound after options that set it (`some n`) or keep it (`none`)**, from `n`. -/
def mxAfter (mxs : List (Option w64)) (n : w64) : w64 := mxs.foldl (fun acc mx => mx.getD acc) n

/-- **The read-only options `o` with the retry bound `n`** (persistent; #101 item 7). -/
def retryOptsMax (o : Loc) (n : w64) : IProp GF :=
  iprop(∃ ov : go_etcd_io.etcd.client.v3.options, o ↦□ ov ∗ ⌜ov.max' = n⌝)

instance retryOptsMax_persistent (o : Loc) (n : w64) : Persistent (retryOptsMax (GF := GF) o n) := by
  unfold retryOptsMax; infer_instance

/-- **Options with no bound's entries** (`reuseOrNewWithCallOptions.spec` at `mxs = []`). -/
theorem optApplyKeeps_nil (ros : List go_etcd_io.etcd.client.v3.retryOption) (kp : Bool) :
    ([∗list] ro ∈ ros, optApplyKeep (GF := GF) ro.applyFunc' kp) ⊢
      [∗list] i ↦ ro ∈ ros, optApplyKeep ro.applyFunc' kp (([] : List (Option w64))[i]?) := by
  simp only [List.getElem?_nil]
  exact .rfl

theorem mxAfter_take_succ (mxs : List (Option w64)) (n : w64) (k : Nat) (m : Option w64)
    (h : mxs[k]? = some m) : mxAfter (mxs.take (k + 1)) n = m.getD (mxAfter (mxs.take k) n) := by
  unfold mxAfter
  rw [List.take_succ, h]
  simp [List.foldl_append]

instance optApplyKeep_persistent (f : GoFunc) (kp : Bool) (mx : Option (Option w64)) :
    Persistent (optApplyKeep (GF := GF) f kp mx) := by
  unfold optApplyKeep; infer_instance

/-- An option keeping the retry policy is one (`kp = false`: nothing said of the policy), with the same
retry bound (#101 item 7: the stream interceptor's options). -/
theorem optApplyKeep_unkeep (f : GoFunc) (kp : Bool) (mx : Option (Option w64)) :
    optApplyKeep (GF := GF) f kp mx ⊢ optApplyKeep f false mx := by
  iintro #Hf
  unfold optApplyKeep
  iintro !> %o %ov %Φ !> Hpre HΦ
  wp_apply Hf $$ Hpre as Hres
  icases Hres with ⟨%ov', Ho, #Hok, %Hm⟩
  iapply HΦ
  iexists ov'
  iframe Ho Hok
  ipureintro; exact ⟨fun h => (by cases h), Hm.2⟩

/-- An option is one with nothing said of the retry bound (the unary interceptor's options). -/
theorem optApplyKeep_unmax (f : GoFunc) (kp : Bool) (mx : Option (Option w64)) :
    optApplyKeep (GF := GF) f kp mx ⊢ optApplyKeep f kp := by
  iintro #Hf
  unfold optApplyKeep
  iintro !> %o %ov %Φ !> Hpre HΦ
  wp_apply Hf $$ Hpre as Hres
  icases Hres with ⟨%ov', Ho, #Hok, %Hm⟩
  iapply HΦ
  iexists ov'
  iframe Ho Hok
  ipureintro; exact ⟨Hm.1, fun m h => (by cases h)⟩

/-- **The read-only options `o` with the retry policy `p`** (persistent; D29). -/
def retryOptsPol (o : Loc) (p : go_etcd_io.etcd.client.v3.retryPolicy) : IProp GF :=
  iprop(∃ ov : go_etcd_io.etcd.client.v3.options, o ↦□ ov ∗ ⌜ov.retryPolicy' = p⌝)

instance retryOptsPol_persistent (o : Loc) (p : go_etcd_io.etcd.client.v3.retryPolicy) :
    Persistent (retryOptsPol (GF := GF) o p) := by
  unfold retryOptsPol; infer_instance

theorem optApplyKeep_ok (f : GoFunc) (kp : Bool) (mx : Option (Option w64) := none) :
    optApplyKeep (GF := GF) f kp mx ⊢ optApplyOk f := by
  iintro #Hf
  unfold optApplyOk
  iintro !> %o %ov %Φ !> Hpre HΦ
  unfold optApplyKeep
  wp_apply Hf $$ Hpre as Hres
  icases Hres with ⟨%ov', Ho, #Hok, -⟩
  iapply HΦ
  iexists ov'
  iframe Ho Hok

/-- The options' fields, split from the struct (`bb_fields_acc`'s idiom). -/
theorem options_fields_acc (l : Loc) (v : go_etcd_io.etcd.client.v3.options) :
    (l ↦ v : IProp GF) ⊢
      structFieldRef go_etcd_io.etcd.client.v3.options go!"retryPolicy" l ↦ v.retryPolicy' ∗
      (∀ p : go_etcd_io.etcd.client.v3.retryPolicy,
        structFieldRef go_etcd_io.etcd.client.v3.options go!"retryPolicy" l ↦ p -∗
        l ↦ { v with retryPolicy' := p }) := by
  iintro H
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
  iStructNamed H
  iframe retryPolicy
  iintro %p Hp
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- The fields of read-only options, read-only. -/
theorem options_fields_ro (l : Loc) (v : go_etcd_io.etcd.client.v3.options) :
    (l ↦□ v : IProp GF) ⊢
      structFieldRef go_etcd_io.etcd.client.v3.options go!"retryPolicy" l ↦□ v.retryPolicy' ∗
      structFieldRef go_etcd_io.etcd.client.v3.options go!"max" l ↦□ v.max' ∗
      structFieldRef go_etcd_io.etcd.client.v3.options go!"backoffFunc" l ↦□ v.backoffFunc' ∗
      structFieldRef go_etcd_io.etcd.client.v3.options go!"retryAuth" l ↦□ v.retryAuth' := by
  iintro #H
  iStructNamed H
  iframe #

/-- A call's `retryOption` (`retryApplyOk`: it writes only `retryPolicy`) builds options. -/
theorem optApplyKeep_of_retryApplyOk (f : GoFunc) :
    retryApplyOk (GF := GF) f ⊢ optApplyKeep f := by
  iintro #Hf
  unfold optApplyKeep
  iintro !> %o %ov %Φ !> ⟨Ho, #Hok⟩ HΦ
  icases options_fields_acc o ov $$ Ho with ⟨Hp, Hback⟩
  unfold retryApplyOk
  wp_apply Hf $$ [Hp] as Hp
  · iframe
  icases Hp with ⟨%p', Hp⟩
  iapply HΦ
  iexists { ov with retryPolicy' := p' }
  isplitl [Hback Hp]
  · iapply Hback $$ Hp
  isplitr
  · unfold optionsOk at *
    iexact Hok
  ipureintro; simp

/-- A call's `retryOption`s build options. -/
theorem optApplyKeep_of_retryApplyOks (ros : List go_etcd_io.etcd.client.v3.retryOption) :
    ([∗list] ro ∈ ros, retryApplyOk (GF := GF) ro.applyFunc') ⊢
      [∗list] ro ∈ ros, optApplyKeep ro.applyFunc' := by
  induction ros with
  | nil =>
    iintro -
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (ro : go_etcd_io.etcd.client.v3.retryOption) =>
      optApplyKeep (GF := GF) ro.applyFunc')).2
    iempintro
  | cons ro ros ih =>
    iintro H
    icases (BigSepL.bigSepL_cons (Φ := fun _ (ro : go_etcd_io.etcd.client.v3.retryOption) =>
      retryApplyOk (GF := GF) ro.applyFunc')).1 $$ H with ⟨#H1, H2⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (ro : go_etcd_io.etcd.client.v3.retryOption) =>
      optApplyKeep (GF := GF) ro.applyFunc')).2
    isplitl []
    · iapply optApplyKeep_of_retryApplyOk $$ H1
    · iapply ih $$ H2

/-- Options built (`optApplyOk`) are built keeping nothing (`optApplyKeep · false`). -/
theorem optApplyKeep_of_ok (f : GoFunc) : optApplyOk (GF := GF) f ⊢ optApplyKeep f false := by
  iintro #Hf
  unfold optApplyKeep
  iintro !> %o %ov %Φ !> Hpre HΦ
  unfold optApplyOk
  wp_apply Hf $$ Hpre as Hres
  icases Hres with ⟨%ov', Ho, #Hok⟩
  iapply HΦ
  iexists ov'
  iframe Ho Hok
  ipureintro; exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩

theorem optApplyKeeps_of_ok (ros : List go_etcd_io.etcd.client.v3.retryOption) :
    ([∗list] ro ∈ ros, optApplyOk (GF := GF) ro.applyFunc') ⊢
      [∗list] ro ∈ ros, optApplyKeep ro.applyFunc' false := by
  induction ros with
  | nil =>
    iintro -
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (ro : go_etcd_io.etcd.client.v3.retryOption) =>
      optApplyKeep (GF := GF) ro.applyFunc' false)).2
    iempintro
  | cons ro ros ih =>
    iintro H
    icases (BigSepL.bigSepL_cons (Φ := fun _ (ro : go_etcd_io.etcd.client.v3.retryOption) =>
      optApplyOk (GF := GF) ro.applyFunc')).1 $$ H with ⟨#H1, H2⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (ro : go_etcd_io.etcd.client.v3.retryOption) =>
      optApplyKeep (GF := GF) ro.applyFunc' false)).2
    isplitl []
    · iapply optApplyKeep_of_ok $$ H1
    · iapply ih $$ H2

/-- **A stream's call options, for `filterCallOptions`** (phase7-s3-interceptor): scalars, or retry
options building options. -/
theorem streamCallOptsOk_A (vs : List GoInterface) :
    streamCallOptsOk (GF := GF) vs ⊢
      [∗list] v ∈ vs, callOptOkA (fun f => optApplyKeep f false) v := by
  induction vs with
  | nil =>
    iintro -
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (v : GoInterface) =>
      callOptOkA (GF := GF) (fun f => optApplyKeep f false) v)).2
    iempintro
  | cons v vs ih =>
    iintro H
    unfold streamCallOptsOk
    icases (BigSepL.bigSepL_cons (Φ := fun _ (v : GoInterface) =>
      streamCallOptOk (GF := GF) v)).1 $$ H with ⟨#H1, H2⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (v : GoInterface) =>
      callOptOkA (GF := GF) (fun f => optApplyKeep f false) v)).2
    isplitl []
    · unfold streamCallOptOk callOptOk callOptOkA
      icases H1 with ((%Hs | ⟨%ro, %Hro, #Ha⟩) | ⟨%ro, %Hro, #Ha⟩)
      · ileft; ipureintro; exact Hs
      · iright; iexists ro
        isplitr
        · ipureintro; exact Hro
        iapply optApplyKeep_of_retryApplyOk $$ Ha
      · iright; iexists ro
        isplitr
        · ipureintro; exact Hro
        iapply optApplyKeep_of_ok $$ Ha
    · iapply ih
      unfold streamCallOptsOk
      iexact H2

/-- Call options holding only scalars are a stream's. -/
theorem streamCallOptsOk_scalar (gs : List GoInterface)
    (h : ∀ v ∈ gs, ∃ (t : go.GoType) (x : val), v = interface.mkOk t x ∧ t ∈ grpcScalarOptTys) :
    ⊢ streamCallOptsOk (GF := GF) gs := by
  induction gs with
  | nil =>
    unfold streamCallOptsOk
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (v : GoInterface) => streamCallOptOk (GF := GF) v)).2
    iempintro
  | cons v gs ih =>
    unfold streamCallOptsOk
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (v : GoInterface) => streamCallOptOk (GF := GF) v)).2
    isplitl []
    · unfold streamCallOptOk callOptOk
      ileft; ileft; ipureintro; exact h v (List.mem_cons_self ..)
    · have := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      unfold streamCallOptsOk at this
      iapply this

/-- A unary call's options are a stream's. -/
theorem streamCallOptsOk_of (vs : List GoInterface) :
    callOptsOk (GF := GF) vs ⊢ streamCallOptsOk vs := by
  induction vs with
  | nil =>
    iintro -
    unfold streamCallOptsOk
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons v vs ih =>
    unfold callOptsOk
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hv, Hvs⟩
    unfold streamCallOptsOk
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hv]
    · unfold streamCallOptOk; ileft; iexact Hv
    · have ih' := ih; unfold callOptsOk streamCallOptsOk at ih'
      iapply ih' $$ Hvs

theorem streamCallOptsOk_app (vs ws : List GoInterface) :
    streamCallOptsOk (GF := GF) vs ∗ streamCallOptsOk ws ⊢ streamCallOptsOk (vs ++ ws) := by
  unfold streamCallOptsOk
  iintro ⟨H1, H2⟩
  iapply BigSepL.bigSepL_append.2
  isplitl [H1]
  · iexact H1
  · iexact H2

theorem streamCallOptsOk_singleton (v : GoInterface) :
    streamCallOptOk (GF := GF) v ⊢ streamCallOptsOk [v] := by
  unfold streamCallOptsOk
  iintro H
  iapply BigSepL.bigSepL_singleton.2
  iexact H

/-- The namespace of the pool of `Client.epMu`'s reader slots. -/
def clientEpN : Namespace := nroot.@"etcd_client_epmu"

/-- **The client `c`'s endpoints and their lock** (persistent; prove-ps2-clientrdlock, 2026-11-24,
decision 1b): its `endpoints` field, read-only once `newClient` has set it (`SetEndpoints`), a slice
of `eps`, read-only; its `epMu`, a non-nil `*RWMutex` whose guard protects nothing (the endpoints
are read-only: `SetEndpoints` runs before the client is shared), with every reader slot in a
level-0 pool (`threadPool.isThreadPoolL`): `Endpoints()` borrows one with its caller's `levelTok 0`
and gives it back after `RUnlock`. -/
def clientEpPool (c : Loc) : IProp GF :=
  iprop(∃ (mu : Loc) (γe : GName) (esl : GoSlice) (eps : List GoString),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"epMu" c ↦□ mu ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"endpoints" c ↦□ esl ∗ esl ↦*□ eps ∗
    sync.isRWMutexGuard mu (fun _ => iprop(True)) ∗
    threadPool.isThreadPoolL clientEpN 0 γe (sync.ownRWMutex mu (fun _ => iprop(True))))

instance clientEpPool_persistent (c : Loc) : Persistent (clientEpPool (GF := GF) c) := by
  unfold clientEpPool; infer_instance

/-- **What the retry interceptor reads of the `*Client` `c`** (persistent; see the file header):
non-nil, its logger, its `Token` and `authTokenBundle` (read-only; a bundle whenever a token), and
(prove-ps2-clientrdlock, 2026-11-24) its endpoints and their lock's reader pool (`clientEpPool`:
`Endpoints()`, which the retry path calls, `isSafeRetry` and the backoff); (#102, 2026-12-25) and grpc's `EnableTracing` is `false` for good
(`tracingOff`, for the dial that refreshes a token). -/
def retryClientOk (c : Loc) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ isClientLogger c ∗
    ∃ (tok : GoString) (atb : GoInterface),
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Token" c ↦□ tok ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"authTokenBundle" c ↦□ atb ∗
      ⌜tok ≠ go!"" → atb ≠ GoInterface.nil⌝ ∗ clientEpPool c ∗ tracingOff)

instance retryClientOk_persistent (c : Loc) : Persistent (retryClientOk (GF := GF) c) := by
  unfold retryClientOk; infer_instance

open Iris.ProofMode in
theorem retryClientOk_tracingOff (c : Loc) : retryClientOk (GF := GF) c ⊢ tracingOff := by
  unfold retryClientOk
  iintro ⟨-, -, %tok, %atb, -, -, -, -, Ht⟩
  iexact Ht

end defs

end EtcdGrove
end Perennial
