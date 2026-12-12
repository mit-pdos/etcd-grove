/-
`buildConfStateFromV3store(lg, be)` (`bootstrap.go:162-165` at the etcd pin), with its body (bootstrap restart S1,
2026-11-29, #34's plan): the configuration of a backend's saved members, for a restart from a WAL without a
snapshot. Lean-first. Its vocabulary: `Proof/.../etcdserver/RestartLeaves.lean` (`membership.learnerOfBk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartLeaves
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackend
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`buildConfStateFromV3store(lg, be)`** on the real backend `d`, with what the membership backend's read
needs (`schema.membershipBackend.MustReadMembersFromBackend.spec`: a pooled reader's resource, the thread token
and the idle membership buckets at `bk`, which decode, `membership.membersDecode bk`): a fresh conf state whose
voters and learners are the IDs of the members `bk` holds (`membership.membersOfBk`), each once, split by their
learner flag (`membership.learnerOfBk`), in one enumeration order of the members' map; its other fields zero.
The pool, the token and the buckets are given back. (mrm-noax, 2026-12-05, coordinator-E #50 7433436655: with the
members buckets in the table and never claimed, `d.P.has`, `rbNoClaim`, what the proved read takes.) -/
abbrev buildConfStateFromV3store.spec : Prop :=
  ∀ (lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (bk : GMap GoString backend.BktData),
  membership.membersDecode bk → d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      backend.rbOwnIn d.γB membership.memberBkts bk }}
    (App (App (Val (@! buildConfStateFromV3store)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #d.be : GoInterface)))
  {{ (cs : raftpb.ConfState), RET #cs; backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB membership.memberBkts bk ∗
      ∃ keys : List w64,
        ⌜(∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome) ∧ keys.Nodup ∧
          cs = { (zero_val raftpb.ConfState) with Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
        cs.Voters' ↦* (keys.filter (fun k => !(membership.learnerOfBk bk k))) ∗
        cs.Learners' ↦* (keys.filter (membership.learnerOfBk bk)) }}

end spec

end EtcdGrove
end Perennial
