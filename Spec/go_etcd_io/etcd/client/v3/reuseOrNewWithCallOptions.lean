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
(`retryOptsAt`). (#101 item 6, 2026-12-21) With `mxs`, one entry per option, each option setting the retry bound
or keeping it (`optApplyKeep`'s `mx`, at `mxs[i]?`), the bound after them (`mxAfter`); `mxs = []` says nothing
(`optApplyKeeps_nil`). -/
abbrev reuseOrNewWithCallOptions.spec : Prop :=
  ∀ (o : Loc) (sl : GoSlice) (ros : List go_etcd_io.etcd.client.v3.retryOption)
    -- (2026-10-21, D29) whether every option keeps the retry policy
    (kp : Bool) (mxs : List (Option w64)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      retryOptsAt o ∗ sl ↦*□ ros ∗ [∗list] i ↦ ro ∈ ros, optApplyKeep ro.applyFunc' kp (mxs[i]?) }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.reuseOrNewWithCallOptions)) (Val #o)) (Val #sl))
  {{ (o' : Loc), RET #o'; retryOptsAt o' ∗
      -- (D29) no options: the options themselves; options keeping the policy keep it
      ⌜ros = [] → o' = o⌝ ∗
      □ (⌜kp = true⌝ -∗ ∀ p : go_etcd_io.etcd.client.v3.retryPolicy,
          retryOptsPol o p -∗ retryOptsPol o' p) ∗
      -- (#101 item 6) the retry bound, with one entry per option
      □ (⌜mxs.length = ros.length⌝ -∗ ∀ n : w64, retryOptsMax o n -∗ retryOptsMax o' (mxAfter mxs n)) }}

end spec

end EtcdGrove
end Perennial
