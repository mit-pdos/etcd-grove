/-
`(*LeaseExpiredNotifier).RegisterOrUpdate` (`server/lease/lease_queue.go`). Lean-first (no Rocq
counterpart); see `Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `mq.RegisterOrUpdate(item)`, `item` a fresh item of id `id` the caller owns, or
(prove-ps2-newlessor3, 2026-11-21: the expiry loop's `expireExists` re-registers the queue's first
item after setting its time) the item the notifier already has under `id`: the notifier stays a
notifier (an item already registered under `id` takes `item`'s time and moves in the heap;
otherwise `item` is pushed and registered). (#90 r24, ledger) The persistent time receipt `⧖ m` is passed on raised by
25, the counted Go instructions the proof claims (`Promote`'s count of its first loop; other callers pass `m = 0`). -/
abbrev lease.LeaseExpiredNotifier.RegisterOrUpdate.spec : Prop :=
  ∀ (np item : Loc) (id k : w64) (M : GMap w64 Loc) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ ⧖ m ∗ notifierAtM np 1 M ∗
      (lwtAt item id k 1 ∨ ⌜M.lookup id = some item⌝) }}
    (App (Val (np @!! go.GoType.PointerType LeaseExpiredNotifier.ty @!! go!"RegisterOrUpdate"))
      (Val #item))
  {{ RET #(); ⧖ (m + 25) ∗ notifierAt np 1 }}

end spec

end EtcdGrove
end Perennial
