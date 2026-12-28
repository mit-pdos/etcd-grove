/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/netutil/normalizeHost.lean`: the body (`pkg/netutil/host_normalize.go:31-57`), over
`net.SplitHostPort`, `strings.Trim`, `net.ParseIP`, `IP.To4` and `IP.String`. (Until 2026-12-28 the trust-boundary axiom
`netutil.normalizeHost.implOk`, of an opaque body.)
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.normalizeHost
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.normalizePort
public import Net.Spec.net.SplitHostPort
public import Net.Spec.net.IP__To4
public import Net.Spec.net.IP__String
public import Spec.net.ParseIP
public import Perennial.Spec.strings.Trim

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The parts of a canonical dotted-IPv4 `host:port`. -/
theorem netutil.ipv4HostPort_parts {h : GoString} (hh : netutil.ipv4HostPort h) :
    ∃ host port, h = host ++ W8 58 :: port ∧ netutil.ipv4Host host ∧ port ≠ [] ∧
      ∀ c ∈ host ++ port, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93 := by
  unfold netutil.ipv4HostPort at hh
  split at hh
  case h_2 => exact hh.elim
  rename_i host port hs
  obtain ⟨h1, h2, h3⟩ := hh
  obtain ⟨u, d, e, hd, hu, -⟩ := netutil.splitBy_two 58 h [] host port hs
  simp only [List.reverse_nil, List.nil_append] at hu
  subst hu
  have hd' : d = W8 58 := BitVec.eq_of_toNat_eq hd
  subst hd'
  refine ⟨host, port, e, h1, h2, fun c hc => ?_⟩
  have hb : c.toNat = 46 ∨ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    rcases List.mem_append.1 hc with hc | hc
    · rcases netutil.ipv4Host_bytes h1 c hc with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] using h)
    · have := h3 c hc
      unfold types.digitByte at this
      exact Or.inr this
  have e58 : (W8 58).toNat = 58 := rfl
  have e91 : (W8 91).toNat = 91 := rfl
  have e93 : (W8 93).toNat = 93 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

theorem netutil.normalizeHost.wp_proof
    (wp_SplitHostPort : _root_.Perennial.net.SplitHostPort.spec (GF := GF) (hG := hG))
    (wp_Trim : _root_.Perennial.strings.Trim.spec (GF := GF) (hG := hG))
    (wp_ParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG))
    (wp_To4 : _root_.Perennial.net.IP.To4.spec (GF := GF) (hG := hG))
    (wp_String : _root_.Perennial.net.IP.String.spec (GF := GF) (hG := hG))
    (wp_normalizePort : netutil.normalizePort.spec (GF := GF) (hG := hG)) :
    netutil.normalizeHost.spec (GF := GF) (hG := hG) := by
  intro h hh
  obtain ⟨host, port, rfl, hip, hpne, hfree⟩ := netutil.ipv4HostPort_parts hh
  have htrim : strings.trim host go!"[]" = host := strings.trim_eq_self _ _ (fun c hc hm => by
    have hf := hfree c (List.mem_append_left _ hc)
    have hm' : c = W8 91 ∨ c = W8 93 := by simpa using hm
    rcases hm' with h | h
    · exact hf.2.1 h
    · exact hf.2.2 h)
  wp_start as -
  wp_auto
  wp_apply wp_SplitHostPort host port hfree
  try wp_auto
  wp_apply wp_Trim host go!"[]" $$ []
  · ipureintro; decide
  rw [htrim]
  try wp_auto
  wp_apply wp_ParseIP host hip as %ip %b ⟨Hip, %hnn, %hb⟩
  try wp_auto
  rw [decide_eq_false hnn]
  wp_auto
  ihave %hl := ownSlice_len _ _ _ $$ Hip
  ihave %hw := ownSlice_wf _ _ _ $$ Hip
  wp_apply wp_To4 ip (DFrac.own 1) b $$ [$Hip] as Hip
  try wp_auto
  have h4 : slice.slice ip w8 (W64 12) (W64 16) ≠ slice.nil := fun h => by
    have h2 : W64 16 - W64 12 = (0 : w64) := congrArg (fun s : GoSlice => s.len) h
    exact absurd h2 (by decide)
  rw [decide_eq_false h4]
  wp_auto
  wp_apply wp_String ip (DFrac.own 1) b $$ [$Hip]
  try wp_auto
  wp_apply wp_normalizePort port hpne
  try wp_auto
  rw [hb, show host ++ (go!":" ++ port) = host ++ W8 58 :: port from rfl]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
