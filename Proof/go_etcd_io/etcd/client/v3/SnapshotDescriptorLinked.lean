/- The Maintenance descriptor fact needed by the Snapshot client. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotConnectionLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The generated Maintenance descriptor has exactly one stream. The
initializer retains its client bit, and at least one bit must be set. -/
theorem snapshotDescriptor_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢
      snapshotDescriptor := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.etcdserverpbInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, ⟨%mds, %sds, Hd, %hf⟩, -⟩
  iunfold go_etcd_io.etcd.cache.v3.pbDescIs at Hd
  icases Hd with ⟨%msl, %ssl, -, -, -, -, #Hs, #Hsds, -⟩
  obtain ⟨_, _, hbit, hflags⟩ := hf
  unfold snapshotDescriptor
  iintro !> %sl %ds %d #Hsl #Hds %hat
  ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hs Hsl
  subst sl
  ihave %hd := ownSlice_agree _ _ _ _ _ $$ Hsds Hds
  subst ds
  ipureintro
  have hc : d.ClientStreams' = false := by
    have h := congrArg (fun xs => xs[0]?) hbit
    simpa [List.getElem?_map, hat] using h
  exact ⟨hc, (hflags d (List.mem_of_getElem? hat)).resolve_left (by simp [hc])⟩

end Perennial.EtcdGrove.backend.SnapshotPipe
