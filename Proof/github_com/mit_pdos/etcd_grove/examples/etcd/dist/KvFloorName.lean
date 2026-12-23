/- What a client holds of a member's KV floor, by the floor's stable name (Lean-first, #102 item 9): the vocabulary the
service table (`MaintService.lean`) and the member's boot (`crash/m1/LeaseBootFloor.lean`) share. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI

variable {GF : BundledGFunctors} [AllG GF]

/-- **The member whose floor has the name `g` has shown a client a KV log of `n` entries** (persistent): every later
answer of the member, by this process or a restarted one, is of a log at least that long (`crash/m1/KvMemberFloor.lean`
keeps it). Nothing at `none`, a member that keeps no floor. -/
def kvFloorSeen (g : Option GName) (n : Nat) : IProp GF :=
  match g with
  | none => iprop(False)
  | some γ => monoNatLbOwn γ n

instance kvFloorSeen_persistent (g : Option GName) (n : Nat) : Persistent (kvFloorSeen (GF := GF) g n) := by
  unfold kvFloorSeen; split <;> infer_instance

/-- The members keep no floor. -/
abbrev noFloor : w64 → Option GName := fun _ => none

end Perennial.EtcdGrove.etcd_dist
