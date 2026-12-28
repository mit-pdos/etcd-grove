/- Concrete Restore configuration used by the backup checker. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreDownloadedLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Fs WalFs
set_option maxRecDepth 32768

local notation "peerURL" => go!"http://127.0.0.1:2381"
local notation "memberName" => go!"copy"

/-- The singleton URL list is already sorted. Evaluate its SHA-1 schedule
as folds so the kernel can check the computed member ID. -/
theorem backupMemberID [GooseExts] [GoGlobalContext] :
    (singleMember memberName peerURL memberName).id = W64 0x88e7fd391112ab7c := by
  change membership.memberIDOf [peerURL] memberName = _
  unfold membership.memberIDOf
  rw [List.mergeSort_singleton, List.flatten_singleton]
  unfold crypto.sha1.sha1 crypto.sha1.compress
  rw [show crypto.sha1.schedule = _ from funext crypto.sha1.schedule_eq]
  decide +kernel

/-- Restore accepts the literals of backup.Run, including the member's
JSON context written to the first WAL entry. -/
theorem backupConfig [GooseExts] [GoGlobalContext] :
    W8 44 ∉ memberName ∧ W8 61 ∉ memberName ∧ types.plainPeerURL peerURL ∧
    netutil.ipv4HostPort (netutil.peerURLOf peerURL).Host' ∧
    (peerURL).length + (memberName).length + 2 < 2 ^ 61 ∧
    (singleMember memberName peerURL memberName).id ≠ W64 0 ∧
    (apply.memberEnc (singleMember memberName peerURL memberName)).length ≤ 2 ^ 20 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_⟩
  · change netutil.ipv4HostPort go!"127.0.0.1:2381"
    decide
  · rw [backupMemberID]
    decide
  · change (apply.memberEnc ⟨(singleMember memberName peerURL memberName).id,
      [peerURL], false, memberName, [], false⟩).length ≤ 2 ^ 20
    rw [backupMemberID]
    simp only [apply.memberEnc, membership.memberEncB, Bool.false_eq_true, ↓reduceIte,
      List.cons_ne_nil, Bool.false_and, membership.jsonStrSlice, membership.jsonStrs]
    decide +kernel

private theorem backupPathFits {p : GoString} (h : p.length < 256) : PathFits p :=
  ⟨by omega, winOk_short h⟩

section paths
variable (root : GoString)
local notation "work" => root
local notation "memberDir" => child (child work go!"out") go!"member"
local notation "snapDir" => child memberDir go!"snap"
local notation "walDir" => child memberDir go!"wal"
local notation "tmpDir" => child memberDir (tmpName go!"wal")

/-- All paths created by Save and Restore fit under any short work directory. -/
theorem backupPathsAt (hroot : root.length ≤ 64) :
    PathFits (child work go!"db") ∧ PathFits (child work (go!"db" ++ go!".part")) ∧
    (snapDir).length < 2 ^ 60 ∧ PathFits memberDir ∧ PathFits (child snapDir go!".touch") ∧
    PathFits walDir ∧ PathFits (child walDir go!".touch") ∧ (walDir).length < 2 ^ 59 ∧
    PathFits tmpDir ∧ PathFits (child tmpDir go!".touch") ∧
    PathFits (child tmpDir (walFileName 0 0)) ∧ PathFits (child walDir (pipeTmp 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try apply backupPathFits
  all_goals
    simp only [child, List.length_append, Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hroot _) (by decide)

end paths


end Perennial.EtcdGrove.restore
end
