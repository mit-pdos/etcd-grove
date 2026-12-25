/- Concrete witnesses for the stable client's filesystem in etcd_robust_backup. -/
module
public import Proof.net.http.ProxyEnv
public import GooseLang.Ext.Fs.Start
public import GooseLang.Ext.Fs.TreeCutProof
public import GooseLang.Ext.Fs.TreeStepLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Fs Robustness WalFs

/-- The durable tree contains just the root /work and its empty child out.
The process starts with an empty environment and no open files. -/
def snapshotDisk : OsState :=
  let st := fsOneRoot go!"/work"
  { st with fs := { st.fs with
      treeDur := (MetaOp.mkdir 0 go!"out" 1).apply st.fs.treeDur
      nextIno := 2 } }

private theorem shortPathFits {p : GoString} (h : p.length < 256) : PathFits p :=
  ⟨by omega, winOk_short h⟩

theorem snapshotDisk_init : FsInit snapshotDisk := by
  obtain ⟨-, -, -, hr, hw, hf, -, -, -, hn⟩ :=
    fsInit_fsOneRoot go!"/work" (rootForm_one go!"work" (by decide))
  refine ⟨rfl, rfl, fun _ h => h, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact treeWf_mkdir hw (.root go!"/work" 0 (List.mem_singleton_self _))
      (by decide : NameOk go!"out") (fsOneRoot_entry _ _ _)
      (by simp [fsOneRoot_mem]) (by simp [snapshotDisk, fsOneRoot])
  · exact fun i h => hf i (named_mkdir _ 0 go!"out" 1 i h)
  · intro i f h
    simp [snapshotDisk, fsOneRoot] at h
  · intro i h
    simp [snapshotDisk, fsOneRoot, GMap.mem_iff] at h
  · intro j hj
    rcases mem_mkdir (fsOneRoot go!"/work").fs.treeDur 0 go!"out" 1 j hj with rfl | rfl | h
    · decide
    · decide
    · rw [(fsOneRoot_mem _ _).mp h]
      decide
  · exact hn.apply (o := .mkdir 0 go!"out" 1) (shortPathFits (p := go!"out") (by decide))

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasFs etcdFsSemStall

def snapshotClientState [GoLocalContext] : state :=
  freshState ((∅ : IdIssueState), snapshotDisk, (default : Net.NetLocal), ((), default, (), ()))

/-- The client process starts with no proxy variable set (#102, 2026-12-25). -/
theorem snapshotClientState_noProxy [GoLocalContext] (k : GoString) (_ : k ∈ http.proxyEnvKeys) :
    (extLocal fsExt snapshotClientState.world).env k = go!"" := rfl

/-- Save can create db.part and publish db beside the empty Restore directory. -/
theorem snapshotClientState_start [GoLocalContext] :
    let st := extLocal fsExt snapshotClientState.world
    ClientStart snapshotClientState ∧
    st.env go!"ETCD_VERIFY" = go!"" ∧ st.env go!"GRPC_BINARY_LOG_FILTER" = go!"" ∧
    (go!"/work", 0) ∈ st.fs.roots ∧
    st.fs.treeDur.entry 0 go!"out" = some (.dir 1) ∧
    (∀ x, st.fs.treeDur.entry 1 x = none) ∧
    NameOk go!"db" ∧
    st.fs.treeDur.entry 0 (go!"db" ++ go!".part") = none ∧
    st.fs.treeDur.entry 0 go!"db" = none := by
  have he : ∀ j b, snapshotDisk.fs.treeDur.entry j b =
      if 1 = j then none else if 0 = j ∧ go!"out" = b then some (.dir 1) else none := by
    intro j b
    simp only [snapshotDisk, entry_mkdir, fsOneRoot_entry]
  refine ⟨snapshotDisk_init, rfl, rfl, List.mem_singleton_self _, ?_, ?_, by decide, ?_, ?_⟩
  · exact (he 0 go!"out").trans (by decide)
  · exact fun x => (he 1 x).trans (by simp)
  · exact (he 0 (go!"db" ++ go!".part")).trans (by decide)
  · exact (he 0 go!"db").trans (by decide)

/-- Both the staged snapshot and the first WAL segment fit on this disk. -/
theorem snapshotDisk_paths :
    PathFits (child go!"/work" (go!"db" ++ go!".part")) ∧
    PathFits (child (child (child (child go!"/work" go!"out") go!"member") (tmpName go!"wal"))
      (walFileName 0 0)) :=
  ⟨shortPathFits (by decide), shortPathFits (by decide)⟩

end Perennial.EtcdGrove.etcd_dist
end
