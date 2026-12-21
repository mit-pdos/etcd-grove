/-
`reuseOrNewWithCallOptions(opt, retryOptions)` (`client/v3/retry_interceptor.go`; unit P3a).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvRetry

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk backoffOk)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `reuseOrNewWithCallOptions(opt, retryOptions)`: `opt` itself if there is no option, otherwise
a copy the options' closures write (`optApplyOk`): read-only options either way
(`retryOptsAt`). (#101 item 7, 2026-12-21) Each option annotated with what it does to the retry
maximum (`ms`, `optApplyKeep`'s `km`), the result's maximum is their fold (`foldMax`) from `o`'s, when
known. -/
abbrev reuseOrNewWithCallOptions.spec : Prop :=
  ∀ (o : Loc) (sl : GoSlice) (ros : List go_etcd_io.etcd.client.v3.retryOption)
    -- (2026-10-21, D29) whether every option keeps the retry policy
    (kp : Bool) (ms : List (Option (Option w64))),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      retryOptsAt o ∗ sl ↦*□ ros ∗ [∗list] ro;m ∈ ros;ms, optApplyKeep ro.applyFunc' kp m }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.reuseOrNewWithCallOptions)) (Val #o)) (Val #sl))
  {{ (o' : Loc), RET #o'; retryOptsAt o' ∗
      -- (D29) no options: the options themselves; options keeping the policy keep it
      ⌜ros = [] → o' = o⌝ ∗
      □ (⌜kp = true⌝ -∗ ∀ p : go_etcd_io.etcd.client.v3.retryPolicy,
          retryOptsPol o p -∗ retryOptsPol o' p) ∗
      -- (#101 item 7) the retry maximum, the options' fold from `o`'s
      □ (∀ (x : w64) (n : w64), ⌜foldMax ms (some x) = some n⌝ -∗ retryOptsMax o x -∗ retryOptsMax o' n) }}

end spec

end EtcdGrove
end Perennial
