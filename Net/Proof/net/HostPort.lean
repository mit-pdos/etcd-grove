/-
The strings of `net.JoinHostPort` and of a domain name (`client/pkg/srv`, 2026-12-28; pure). Lean-first.
-/
module

public import Net.Proof.net.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net

/-- `net.JoinHostPort(host, port)`: `[host]:port` if `host` has a colon, `host:port` otherwise. -/
def joinHostPortF (host port : GoString) : GoString :=
  if W8 58 ∈ host then go!"[" ++ host ++ go!"]:" ++ port else host ++ go!":" ++ port

/-- A byte of a domain name: a letter, a digit, `-`, `_` or `.`. -/
def domainByte (c : w8) : Prop :=
  (97 ≤ uint.nat c ∧ uint.nat c ≤ 122) ∨ (65 ≤ uint.nat c ∧ uint.nat c ≤ 90) ∨
    (48 ≤ uint.nat c ∧ uint.nat c ≤ 57) ∨ c = W8 45 ∨ c = W8 95 ∨ c = W8 46

/-- **What a client may rely on of a name `isDomainName` accepts** (`net/dnsclient.go`; the rest of its rules, on
labels and dots, is left out): at most 254 bytes, each a letter, a digit, `-`, `_` or `.`. -/
def domainName (s : GoString) : Prop := s.length ≤ 254 ∧ ∀ c ∈ s, domainByte c

theorem domainName.no_colon {s : GoString} (h : domainName s) : W8 58 ∉ s := by
  intro hc
  have := h.2 _ hc
  revert this; unfold domainByte; decide

end net

end Perennial
