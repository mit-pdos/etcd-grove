/- Successful URL parsing for etcd's per-endpoint gRPC dial targets. -/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.net.url.ParseDefs
import Proof.google_golang_org.grpc.ParseTargetDial

@[expose] public section

namespace Perennial
namespace EtcdGrove

open net.url

/-- A valid scheme and nonempty host followed by a path without a control byte,
fragment marker or percent escape always parse. A query may shorten the path. -/
theorem parseURL_hostTarget_noEsc (scheme h p : GoString) (hs : grpcSchemeOk scheme)
    (hne : h ≠ []) (hh : ∀ b ∈ h, grpcHostByteOk b)
    (hp : ∀ b ∈ p, b ≠ W8 35 ∧ b ≠ W8 37 ∧ ctlByte b = false) :
    ∃ r, parseURL (scheme ++ go!"://" ++ h ++ go!"/" ++ p) = .ok r := by
  have hfrag : W8 35 ∉ scheme ++ go!"://" ++ h ++ go!"/" ++ p := by
    intro hm
    simp only [List.mem_append] at hm
    rcases hm with (((hm | hm) | hm) | hm) | hm
    · exact (schemeByte_not _ hs _ hm).1 rfl
    · revert hm; decide
    · exact (hostByte_not _ (hh _ hm)).1 rfl
    · revert hm; decide
    · exact (hp _ hm).1 rfl
  have hctl : containsCTL h = false := by
    unfold containsCTL
    rw [List.any_eq_false]
    intro b hb
    have hb' : passthroughByteOk b := by
      have := hh b hb
      unfold grpcHostByteOk at this
      unfold passthroughByteOk
      omega
    simp [(passthroughByteOk_facts _ hb').2.2.2]
  have pctl : containsCTL p = false := by
    unfold containsCTL
    rw [List.any_eq_false]
    intro b hb
    simp [(hp b hb).2.2]
  have hpath : ∀ b ∈ 47#8 :: (queryOf p).1, b ≠ W8 37 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · decide
    · exact (hp b ((queryOf_fst_prefix p).subset hb)).2.1
  unfold parseURL internal.stringslite.cut
  rw [show go!"#" = [W8 35] from rfl, index_single_neg _ _ hfrag, ite_eq_right (by decide)]
  dsimp only
  rw [parseF_hostTarget _ _ _ hs hne hh]
  simp only [containsCTL_append, containsCTL_schemeOk _ hs, hctl, pctl,
    show containsCTL go!"://" = false from rfl, show containsCTL go!"/" = false from rfl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold withPath setRawF
  rw [unescapeF_path_noPct _ hpath]
  exact ⟨_, rfl⟩

/-- In particular the endpoint in an etcd dial target can be a host and port. -/
theorem parseURL_hostTarget_plain (scheme h p : GoString) (hs : grpcSchemeOk scheme)
    (hne : h ≠ []) (hh : ∀ b ∈ h, grpcHostByteOk b) (hp : ∀ b ∈ p, passthroughByteOk b) :
    ∃ r, parseURL (scheme ++ go!"://" ++ h ++ go!"/" ++ p) = .ok r := by
  apply parseURL_hostTarget_noEsc _ _ _ hs hne hh
  intro b hb
  obtain ⟨hn, -, he, hc⟩ := passthroughByteOk_facts b (hp b hb)
  exact ⟨hn, he, hc⟩

end EtcdGrove
end Perennial
