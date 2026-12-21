/- The retention permit allows a compaction. A hash reader also needs
evidence that a committed entry accounted for the revision it sees. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseInterp] {GF : BundledGFunctors}
variable [Gg : GooseGlobalGS HasLC.hasLC GF]

namespace CorruptionCheck

def compactCommitted (γr : ReadNames) (c : Int) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜c ≤ crevOf γr.kv A⌝)

instance compactCommitted_persistent (γr : ReadNames) (c : Int) :
    Persistent (compactCommitted (GF := GF) γr c) := by
  unfold compactCommitted; infer_instance

instance compactCommitted_timeless (γr : ReadNames) (c : Int) :
    Timeless (compactCommitted (GF := GF) γr c) := by
  unfold compactCommitted; infer_instance

end CorruptionCheck

/-- A corrupt applier refuses every compaction. Its generic precondition
still asks for a permit, even though it never enters the store. -/
def kvCpAt (γr : ReadNames) (c : Int) : IProp GF :=
  iprop(kvCpOk γr.kv c ∗ (⌜apply.chainCompacts γr.kv.ch0 = false⌝ ∨
    CorruptionCheck.compactCommitted γr c))

instance kvCpAt_persistent (γr : ReadNames) (c : Int) :
    Persistent (kvCpAt (GF := GF) γr c) := by
  unfold kvCpAt kvCpOk; infer_instance

instance kvCpAt_timeless (γr : ReadNames) (c : Int) :
    Timeless (kvCpAt (GF := GF) γr c) := by
  unfold kvCpAt kvCpOk; infer_instance

theorem kvCpAt_of_log (γr : ReadNames) (A : List EntryModel) (c : Int)
    (hc : apply.chainCompacts γr.kv.ch0 = true → c ≤ crevOf γr.kv A) :
    kvCpOk (GF := GF) γr.kv c ∗ srvRLogLb γr.raft A ⊢ kvCpAt γr c := by
  iintro ⟨Hcp, #HA⟩
  iunfold kvCpAt
  iframe Hcp
  cases h : apply.chainCompacts γr.kv.ch0 with
  | false => ileft; ipureintro; rfl
  | true =>
    iright
    iunfold CorruptionCheck.compactCommitted
    iexists A
    iframe HA
    ipureintro; exact hc h

theorem kvCpAt_committed (γr : ReadNames) (c : Int)
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    kvCpAt (GF := GF) γr c ⊢ CorruptionCheck.compactCommitted γr c := by
  iintro H
  iunfold kvCpAt at H
  icases H with ⟨-, %h | Hc⟩
  · simp [hc] at h
  · iexact Hc

end Perennial.EtcdGrove
end
