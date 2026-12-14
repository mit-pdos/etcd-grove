/- The initial history has no physical key entries. Its compaction
revision also rules out both the finished and scheduled records. -/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreImageOpen

public section
noncomputable section
namespace Perennial.EtcdGrove.mvcc.api

/-- The converse of mvccImageOk_fresh, for either value of the resume
flag. The initial compaction revision is essential to this statement. -/
theorem mvccImageOk_start [GooseExts] (D : backend.Data) (u : Bool)
    (h : mvccImageOk D mvccStart.log mvccStart.crev u) :
    (∀ k, backend.dget D keyName k = none) ∧
    backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName schedKeyBytes = none ∧
    backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName finKeyBytes = none := by
  unfold mvccImageOk at h
  obtain ⟨rc,ents,hk,hf,hs,_,hp,hcut,hc,_⟩ := h
  have hrc := CmpRecs.empty_of_crev rc hp hc
  subst rc
  have hsub : ents.Sublist (logEnts [[], []] 0 2) := hcut.1
  rw [snap.logEnts_init] at hsub
  have he : ents = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hsub.length_le)
  subst ents
  refine ⟨?_,hs,hf⟩
  intro k
  rw [hk]; rfl

end Perennial.EtcdGrove.mvcc.api
