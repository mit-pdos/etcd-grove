/-
The proof of `netutil.URLStringsEqual(ctx, lg, a, b)` (`pkg/netutil/netutil.go:184-197`) on two slices of the same list
of at most one plain peer URL string: the length check, `stringsToURLs` of each, `urlsEqual`. Lean-first (m1-adv,
2026-12-11).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.URLStringsEqual
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.stringsToURLs
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.urlsEqual

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

theorem netutil.URLStringsEqual.wp_proof
    (hStr : netutil.stringsToURLs.spec (GF := GF) (hG := hG))
    (hEq : netutil.urlsEqual.spec (GF := GF) (hG := hG)) :
    netutil.URLStringsEqual.spec (GF := GF) (hG := hG) := by
  intro ctx lg sa sb dqa dqb ss hlen hss hip
  wp_start as ⟨Ha, Hb⟩
  ihave %Hal := ownSlice_len _ _ _ $$ Ha
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hab : sa.len = sb.len := by
    obtain ⟨h1, h3⟩ := Hal; obtain ⟨h2, h4⟩ := Hbl
    word
  wp_auto
  wp_if_destruct
  all_goals try (exfalso; exact Hif hab)
  wp_apply (hStr sa dqa ss hss) $$ [Ha] as %ua ⟨Ha, Hua⟩
  · iframe #; iexact Ha
  (try wp_auto)
  wp_apply (hStr sb dqb ss hss) $$ [Hb] as %ub ⟨Hb, Hub⟩
  · iframe #; iexact Hb
  (try wp_auto)
  wp_apply (hEq ctx lg ua ub (ss.map netutil.peerURLOf) (by simpa using hlen)
      (fun u hu => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
        exact hip s hs)) $$ [Hua Hub]
  · iframe #; iframe
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
