/- A one-voter deployment may publish a snapshot before it has applied
the initial member entry. Both images admit the same restore procedure. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.ObserveOneVoterLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimSourceLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris backend backend.SnapshotPipe
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def bootImage (D : Data) (T : Nat) : Prop :=
  validImage D T ∧ (∃ old, sourceMembers D old) ∧
    bktEnts (bktOf D mvcc.membersRemovedBI.name) = []

theorem oneVoterImage.bootImage {D : Data} {T : Nat} (h : oneVoterImage D T) :
    restore.bootImage D T := by
  obtain ⟨hv, ⟨id, v, hm⟩, hr⟩ := h
  exact ⟨hv, ⟨some id, v, hm⟩, hr⟩

end Perennial.EtcdGrove.restore
