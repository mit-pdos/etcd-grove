/-
**The WAL's start position as a `wal.Position`** (etcd-io/etcd#19693, "Bootstrap from backend position":
`Open`, `OpenForRead`, `openAtPosition`, `selectWALFiles` and `Verify` take a `Position{Term, Index}` by
value in place of a `*walpb.Snapshot`, and the WAL's `start` field holds one). `walPos s` is the position of
the pair `s = (index, term)` the WAL's specs index by.
-/
module

public import Code.go_etcd_io.etcd.server.v3.storage.wal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

variable [GooseExts]

/-- The position of `s = (index, term)`. -/
def walPos (s : w64 × w64) : go_etcd_io.etcd.server.v3.storage.wal.Position :=
  ⟨s.2, s.1⟩

@[simp] theorem walPos_Index (s : w64 × w64) : (walPos s).Index' = s.1 := rfl
@[simp] theorem walPos_Term (s : w64 × w64) : (walPos s).Term' = s.2 := rfl

end EtcdGrove
end Perennial
