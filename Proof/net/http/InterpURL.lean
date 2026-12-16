/-
**`urlOf`'s shared interpretation** (etcd-grove#94 pinH H1v, 2026-12-16; `Interp.lean`): what the translated
`url.URL.String` returns for `url.URL{Scheme: "http", Host: host, Path: path}`, `net.url.urlStrOf host path`
(`Proof/net/url/Defs.lean`; `URL.String.spec`, `Spec/net/url/URL__String.lean`, proved over the translated body in
`Proof/net/url/URL__String.lean`, gives `urlStringF u`, which `urlStringF_http` turns into `urlStrOf`). Untrusted.
-/
module

public import Proof.net.http.Boundary
public import Proof.net.url.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

/-- `urlOf`'s interpretation: go1.27.3 `net/url/url.go:798-872`'s `URL.String` of
`url.URL{Scheme: "http", Host: host, Path: path}`: `http:`, then `//` unless host and path are both empty
(`url.go:830-832`), the host escaped in mode `encodeHost` (`url.go:837-839`), a `/` between a non-empty host and an
escaped path not starting with `/` (`url.go:850-852`), and the escaped path (`EscapedPath`, `url.go:842`; `RawPath`
empty: `escape(path, encodePath)`, or `"*"` for `"*"`). -/
def urlOf.interp (host path : GoString) : GoString := _root_.Perennial.net.url.urlStrOf host path

open _root_.Perennial.net.url in
/-- A byte `hostByteNoEscape` admits (a letter, a digit, `.`, `-`, `:`) is not escaped in a host. -/
theorem shouldEscapeRef_host_of (c : w8) (h : hostByteNoEscape c) : shouldEscapeRef c mHost = false := by
  have hc : c = BitVec.ofNat 8 c.toNat := by simp
  unfold hostByteNoEscape at h
  unfold shouldEscapeRef inR
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h
  · simp [Nat.ble_eq, h1, h2]
  · simp [Nat.ble_eq, h1, h2]
  · simp [Nat.ble_eq, h1, h2]
  all_goals (rw [hc, h]; decide)

open _root_.Perennial.net.url in
/-- `escape` keeps a string of `hostByteNoEscape` bytes in mode `encodeHost`. -/
theorem escapeF_host_of (host : GoString) (h : ∀ c ∈ host, hostByteNoEscape c) :
    escapeF host mHost = host := by
  induction host with
  | nil => rfl
  | cons c l ih =>
    have hc := shouldEscapeRef_host_of c (h c (by simp))
    have hl := ih (fun x hx => h x (by simp [hx]))
    unfold escapeF at hl ⊢
    rw [List.flatMap_cons, hl]
    have h32 : (c == W8 32 && mHost == mQueryComponent) = false := by
      simp only [Bool.and_eq_false_iff]; right; decide
    simp only [h32, hc, Bool.false_eq_true, ↓reduceIte, List.singleton_append]

/-- Every byte of a grammar host (`urlHostOk`) is `hostByteNoEscape`. -/
theorem urlHostOk_noEscape (host : GoString) (h : urlHostOk host) : ∀ c ∈ host, hostByteNoEscape c := by
  intro c hc
  obtain ⟨h0, h1, hl, hr⟩ := h
  have hi : host.idxOf (58 : w8) < host.length := by omega
  have hget : host[host.idxOf (58 : w8)] = (58 : w8) := List.getElem_idxOf hi
  rw [← List.take_append_drop (host.idxOf (58 : w8)) host] at hc
  rcases List.mem_append.mp hc with hc | hc
  · have := hl c hc
    unfold urlHostByte at this; unfold hostByteNoEscape; omega
  · rw [List.drop_eq_getElem_cons hi, hget] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · subst hc; unfold hostByteNoEscape; right; right; right; right; right; decide
    · have := hr c hc
      unfold hostByteNoEscape; omega

open _root_.Perennial.net.url in
/-- **`urlOf.interp` of a grammar host and a path starting with `/`**: `http://`, the host, the path escaped in
mode `encodePath` (go1.27.3 `url.go:830-852`: `//` as the host is non-empty, the host unescaped, no `/` added as the
escaped path starts with `/`, which `encodePath` keeps). -/
theorem urlOf.interp_plain (host path : GoString) (hh : urlHostOk host) (hp : path.head? = some (W8 47)) :
    urlOf.interp host path = go!"http://" ++ host ++ escapeF path mPath := by
  have hne : host ≠ [] := by
    intro h; obtain ⟨h0, h1, -⟩ := hh; rw [h] at h1; simp at h1
  obtain ⟨rest, rfl⟩ : ∃ rest, path = W8 47 :: rest := by
    cases path with
    | nil => simp at hp
    | cons c r => simp only [List.head?_cons, Option.some.injEq] at hp; exact ⟨r, by rw [hp]⟩
  have hep : escapedPathF [] (W8 47 :: rest) = escapeF (W8 47 :: rest) mPath := by
    unfold escapedPathF; simp
  have h47 : escapeF (W8 47 :: rest) mPath = W8 47 :: escapeF rest mPath := by
    have hs : shouldEscapeRef (W8 47) mPath = false := by decide
    have h32 : (W8 47 == W8 32 && mPath == mQueryComponent) = false := by decide
    unfold escapeF
    rw [List.flatMap_cons]
    simp only [h32, hs, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
  unfold urlOf.interp urlStrOf
  rw [hep, h47, escapeF_host_of host (urlHostOk_noEscape host hh)]
  simp [hne]

end http
end EtcdGrove
end Perennial
