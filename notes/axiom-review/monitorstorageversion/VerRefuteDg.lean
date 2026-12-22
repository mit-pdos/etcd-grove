module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
@[expose] public section
namespace Perennial
namespace EtcdGrove
variable [GooseExts]
/-- With `clusterMMOk`, `3.7.0` is no longer an accepted cluster version. -/
theorem not_ver37 : ¬ apply.semverAtMostServer go!"3.7.0" := by
  have h1 : semver.parse go!"3.7.0" = some ⟨W64 3, W64 7, W64 0, go!"", go!"", go!"3.7.0"⟩ := by
    unfold semver.parse
    rw [show semver.parseFields go!"3.7.0" = some (W64 3, W64 7, W64 0, go!"", go!"") by decide]; rfl
  have h2 : semver.parse apply.serverVersionStr =
      some ⟨W64 3, W64 8, W64 0, go!"alpha.0", go!"", apply.serverVersionStr⟩ := by
    unfold semver.parse
    rw [show semver.parseFields apply.serverVersionStr = some (W64 3, W64 8, W64 0, go!"alpha.0", go!"") by decide]; rfl
  rintro ⟨x, xs, hx, -, -, -, hm⟩
  obtain rfl := Option.some.inj (h1.symm.trans hx)
  rcases hm with ⟨-, hm⟩ | ⟨xs', hs', -, hm⟩
  · exact absurd (show W64 7 = W64 0 from hm) (by decide)
  · obtain rfl := Option.some.inj (h2.symm.trans hs')
    exact absurd (show W64 7 = W64 8 from hm) (by decide)
/-- So no monitor's request sets it. -/
theorem not_ver37_monitorReq (lid : w64) (rq : apply.IRRModel) (h : monitorReq lid rq) :
    rq.clusterVersionSet ≠ some go!"3.7.0" := fun hv => not_ver37 (h.2.2 _ hv)
/-- Nor does an image that `Recover` accepts hold it. -/
theorem not_ver37_image (r : GMap GoString backend.BktData) (ms : GMap w64 apply.MemberM)
    (h : membership.clusterImageOk r ms) :
    ∀ s, ((r.lookup go!"cluster").getD ∅).lookup apply.clusterVersionKey = some s → ∃ v, s = apply.semverNorm v ∧ apply.semverAtMostServer v ∧ v ≠ go!"3.7.0" := by
  intro s hs
  unfold membership.clusterImageOk membership.memBucketsOk at h
  have h' := h
  obtain ⟨v, h1, -, h3⟩ := (by simp_all : ∃ v, s = apply.semverNorm v ∧ apply.semverValid v ∧ apply.semverAtMostServer v)
  exact ⟨v, h1, h3, fun e => not_ver37 (e ▸ h3)⟩
#print axioms not_ver37_monitorReq
#print axioms not_ver37_image
end EtcdGrove
end Perennial
