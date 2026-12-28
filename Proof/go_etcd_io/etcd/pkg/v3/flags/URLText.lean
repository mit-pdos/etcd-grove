/-
The text of a plain URL (`http://host:port`): it has no comma, and `URL.String` of its parse is the text again.
Pure. Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs
public import Proof.net.http.InterpURL

@[expose] public section

namespace Perennial
namespace EtcdGrove

namespace flags

theorem split_plain (s : GoString) (h : types.plainPeerURL s) :
    _root_.Perennial.strings.split s go!"," = [s] :=
  _root_.Perennial.strings.split_not_found s _ fun _ hj =>
    types.plainPeerURL_noComma s h (List.drop_subset _ _ (hj.subset (by decide)))

/-- What `URL.String`'s spec asks of a URL. -/
theorem plain_fields [GooseExts] [GoGlobalContext] {s : GoString} {u : _root_.Perennial.net.url.URL}
    (h : types.parsedPeerURL s u) :
    u.Scheme' ≠ [] ∧ u.Opaque' = [] ∧ u.User' = null ∧ u.OmitHost' = false ∧ u.Fragment' = [] := by
  obtain ⟨h1, h2, h3, h4, -, -, -, -, h9, -⟩ := h
  have he : stringToGoString "" = ([] : GoString) := by simp [stringToGoString]
  rw [he] at h2 h4
  exact ⟨by rw [h1]; decide, h2, h3, h9, h4⟩

theorem urlString_plain [GooseExts] [GoGlobalContext] (s : GoString) (u : _root_.Perennial.net.url.URL)
    (h : types.parsedPeerURL s u) : _root_.Perennial.net.url.urlStringF u = s := by
  obtain ⟨h1, -, -, -, h5, h6, -, h8, -, h10, h11, h12⟩ := h
  have he : stringToGoString "" = ([] : GoString) := by simp [stringToGoString]
  rw [he] at h5 h6 h10
  have h0 : u.Host' ≠ [] := fun e => by rw [e] at h11; exact absurd h11 (by decide)
  rw [_root_.Perennial.net.url.urlStringF_http u h1 h6 h5 h8, h12, h10]
  unfold _root_.Perennial.net.url.urlStrOf
  rw [http.escapeF_host_of _ (http.urlHostOk_noEscape _ h11)]
  have hp : _root_.Perennial.net.url.escapedPathF [] [] = [] := by decide
  simp [hp, h0]

end flags

end EtcdGrove
end Perennial
