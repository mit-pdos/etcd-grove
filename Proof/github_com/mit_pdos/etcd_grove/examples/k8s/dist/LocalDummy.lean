/- Lean-first (no Rocq counterpart).
# `k8s/dist`: a local ghost state to instantiate the start's lemmas at (K12 S8, K12b-28)

The start update (`K8sBootNC`) has only the global ghost state; the start's lemmas (`k8s_startG`) are
stated under `HeapGS` and use only its global part. `localDummy` is a `GooseLocalGS etcdDistGF` (arbitrary
names) at which they are instantiated; nothing is owned at it.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExts
@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasClock

/-- A local ghost state of `etcdDistGF` over `etcdNetExts` (see the file header). -/
@[instance_reducible] def localDummy [lctx : GoLocalContext] : GooseLocalGS etcd_dist.etcdDistGF where
  gooseExtsLocalGS := by
    refine (?_, ?_, ?_, ?_, ?_, PUnit.unit)
    · exact ⟨etcd_dist.etcdDistGF_allG, default⟩
    · exact ⟨etcd_dist.etcdDistGF_allG, default, default, default, default, default, default, default, default, default,
        default, default, default, default, default, default, default, default, fun _ => go!"", []⟩
    · exact ⟨etcd_dist.etcdDistGF_allG, default, default⟩
    · exact ()
    · exact ⟨etcd_dist.etcdDistGF_allG, default, default, default⟩
  goose_go_local_context := lctx
  goose_na_heapGS := ⟨etcd_dist.etcdDistGF_gooseGpreS.goose_preG_heap.na_heap_preG_inG, default⟩
  goose_go_stateGS := goStateGSUpdatePre _ etcd_dist.etcdDistGF_gooseGpreS.goose_preG_go_state
    etcd_dist.etcdDistGF_allG default default
  goose_threadGS := ⟨default, 2, by decide⟩
  goose_crashGS := ⟨default⟩

end k8s_dist
end EtcdGrove
end Perennial
end
