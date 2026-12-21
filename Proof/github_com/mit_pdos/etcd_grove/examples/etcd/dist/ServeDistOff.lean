/- Lean-first (no Rocq counterpart).

**`Serve_dist.specOff`, proved over named laws** (#84 part 2, step C, 2026-12-05; `notes/p2-serve.md`,
`notes/p2-serve-nr-interface.md`): `Serve(s, a)` of a started auth-off member at the address `etcdAddrAt` set to
etcd's table. Unlinked: its hypotheses `Serve_dist.kvNR.law` (part (ii)) and `Serve_dist.servesOff.law` (proved,
`ServeOffLinked.lean`) are laws (`ServeOffLaws.lean`). Once they are, `Serve_dist.spec_of_split` gives
`Serve_dist.spec` from this theorem and the auth-on half `Serve_dist.specOn`, which stays the axiom.

The steps: `memberUpL`'s parts (the server views at `ρ.kv.au = false` and `srvAuthLb`; until no-mode N3 m5a,
2026-12-06, at `E.authOn = false`, through `serveViews_off`); `etcdAddrAt`'s
`addrProto` (`grpcAddrAt_proto`); `Serve` at the set address (`etcdstart.Serve.specAt`), whose ghost step builds
the right to serve etcd's table (`grpcServeTokAt`: the server's configuration being built on the open listener,
its distinct names and `grpcServes`, from `servesOff.law`; `grpcRepliesFit`; the address fact itself).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistSplit
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistCanonical

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Serve_dist.specOffNP`, for any assumption `Pre` on the member** (narrow R1, 2026-12-21: `wp_proofOffN` over
`servesOff.lawP Pre`, the caller's `□ ∀ E, Pre s E` passed to it at the member's `E`; #98 srvd-off, 2026-12-19: at `Serve_dist.specN`'s slots, the member's process fact and
`srvLeaseRdN`, which are all `servesOff.law` takes of its peer control and lease part; `Serve.specAt` takes neither). -/
theorem Serve_dist.wp_proofOffNP (Pre : Loc → apply.AEnv GF → IProp GF)
    (wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG))
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG))
    (h_servesOff : Serve_dist.servesOff.lawP (GF := GF) (hG := hG) Pre) :
    Serve_dist.specOffNP (GF := GF) (hG := hG) Pre := by
  intro hTB hRB π s a ρ E₀ lg γn mid Γ wl hA
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha, #HPre⟩
  obtain ⟨Hms, Hbuq, Hfit, HL, Hcg⟩ := Hp
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  iunfold etcdstart.memberUpL at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpool, -, #Hrev, -, #HreqM, #HrdM, #Hlb, Hgo, Hlg, Hrr, Hwb, #Hsf, Hbemu,
    Hpc, #Hlr, -, #Hcca⟩
  obtain ⟨-, Hau, ⟨γa, HEa⟩, Hlg', Htos, Hwpi, Hls, Hmto⟩ := Hpm
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
  ihave #Hpv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- (FIT (A) step 2) the member's pin, from the cluster's (its KV names `kvCongr` to the view's)
  ihave #Hpin : kvWlIs ρ.rd.kv wl $$ []
  · rw [kvWlIs_congr Hcg.wlg, ← kvWlIsM_false, ← hA]; iexact HpinΓ
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.rd.kv wl $$ []
  · rw [Hau, kvWlIsM_false]; iexact Hpin
  iunfold etcdAddrAtW at Ha
  icases Ha with ⟨%σ, #Hga⟩
  ihave ⟨%P, %P', #Hap⟩ := grpcAddrAt_proto a (etcdSvcW (GF := GF) Γ wl mid) $$ Hga
  subst Hlg'
  wp_apply (wp_ServeAt s a P P' E { ρ with wait := γw } ρ.rd wl cfg (fun _ _ _ => iprop(True)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hrr Hpc] as %err -
  · iframe Hz Hwb Hlg Hbemu Hgo
    iframe #
    isplitr
    · ipureintro; exact ⟨Htos, Hwpi, Hms, Hbuq, Hany, Htb, Hmto⟩
    iintro %gs %lis %cid %mid' %R Hup
    ihave #HPreE := HPre $$ %E
    imod (h_servesOff h_kvNR Hms s a { ρ with wait := γw } E cfg mid Γ wl γn gs lis cid mid' R hA Hau
        (fun _ => Hls) Hcg HL Hfit) $$ [Hrr Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hrr Hpc Hup
      iframe #
      iunfold etcdAddrAtW
      iexists σ
      iexact Hga
    imodintro
    isplitl [Hnew Hlis Hsv]
    · iexists etcdSvcW (GF := GF) Γ wl mid
      iapply grpcServeTok_at
      iunfold grpcServeTokAt
      iexists c, svcs
      isplitl [Hnew]; · iexact Hnew
      isplitl [Hlis]; · iexact Hlis
      isplitr; · ipureintro; exact Hnd
      isplitr; · ileft; ipureintro; exact Hfit
      isplitr
      · iexists inferInstance, π, σ
        iexact Hga
      iexact Hsv
    itrivial
  iapply HΦ
  ipureintro; trivial

/-- **`Serve_dist.specOffN`**: `wp_proofOffNP` at the trivial assumption, over `servesOff.law` under the premise
`leasePeersOk` (`servesOff.lawP_of_law`, `specOffN_of_P`). -/
theorem Serve_dist.wp_proofOffN
    (wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG))
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG))
    (h_servesOff : Serve_dist.servesOff.law (GF := GF) (hG := hG)) :
    Serve_dist.specOffN (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl hA hlp
  exact Serve_dist.specOffN_of_P
    (Serve_dist.wp_proofOffNP _ wp_ServeAt h_kvNR (Serve_dist.servesOff.lawP_of_law h_servesOff hlp))
    s a ρ E₀ lg γn mid Γ wl hA hlp

/-- **`Serve_dist.specOff`**, from `wp_proofOffN` (`specOff_of_N`). -/
theorem Serve_dist.wp_proofOff
    (wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG))
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG))
    (h_servesOff : Serve_dist.servesOff.law (GF := GF) (hG := hG)) :
    Serve_dist.specOff (GF := GF) (hG := hG) :=
  Serve_dist.specOff_of_N (Serve_dist.wp_proofOffN wp_ServeAt h_kvNR h_servesOff)

/-- **`Serve_dist.specCanonOffNone` (theorem A's `Serve`), proved over the same laws** (hServe H3, 2026-12-10;
coordinator-E #92 7587361108): `wp_proofOff` at the keep mode `K` (`memberUpLK`, whose stop right, the only part `K`
changes, `Serve` never uses: dropped as there), any lessor name `γl` (the table at `.none` names none:
`servesOff.law`'s tie is premised only outside `.none`) and workload `none`. -/
theorem Serve_dist.wp_proofOffNone
    (wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG))
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG))
    (h_servesOff : Serve_dist.servesOff.law (GF := GF) (hG := hG)) :
    Serve_dist.specCanonOffNone (GF := GF) (hG := hG) := by
  intro hTB hRB π s a ρ E₀ lg γn mid Γ γl K hA hlmN hlp
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hbuq, Hfit, HL, Hcg⟩ := Hp
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  iunfold etcdstart.memberUpLK at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpool, -, #Hrev, -, #HreqM, #HrdM, #Hlb, Hgo, Hlg, Hrr, Hwb, #Hsf, Hbemu,
    Hpc, #Hlr, -, #Hcca⟩
  obtain ⟨-, Hau, ⟨γa, HEa⟩, Hlg', Htos, Hwpi, -, Hmto⟩ := Hpm
  -- (#98 srvd-off) the law's narrowed parts
  ihave Hpc := etcdstart.srvPeerCtl_procOk γn s mid $$ Hpc
  ihave #Hlr := etcdstart.srvLeaseRd_N s E _ $$ Hlr
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
  ihave #Hpv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- (FIT (A) step 2) the member's pin, from the cluster's (its KV names `kvCongr` to the view's)
  ihave #Hpin : kvWlIs ρ.rd.kv none $$ []
  · rw [kvWlIs_congr Hcg.wlg, ← kvWlIsM_false, ← hA]; iexact HpinΓ
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.rd.kv none $$ []
  · rw [Hau, kvWlIsM_false]; iexact Hpin
  iunfold etcdAddrAtW at Ha
  icases Ha with ⟨%σ, #Hga⟩
  ihave ⟨%P, %P', #Hap⟩ := grpcAddrAt_proto a (etcdSvcW (GF := GF) Γ none mid) $$ Hga
  subst Hlg'
  wp_apply (wp_ServeAt s a P P' E { ρ with wait := γw } ρ.rd none cfg (fun _ _ _ => iprop(True)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hrr Hpc] as %err -
  · iframe Hz Hwb Hlg Hbemu Hgo
    iframe #
    isplitr
    · ipureintro; exact ⟨Htos, Hwpi, Hms, Hbuq, Hany, Htb, Hmto⟩
    iintro %gs %lis %cid %mid' %R Hup
    imod (h_servesOff h_kvNR Hms s a { ρ with wait := γw } E cfg mid Γ none γn gs lis cid mid' R hA hlp Hau
        (fun h => absurd hlmN h) Hcg HL Hfit) $$ [Hrr Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hrr Hpc Hup
      iframe #
      iunfold etcdAddrAtW
      iexists σ
      iexact Hga
    imodintro
    isplitl [Hnew Hlis Hsv]
    · iexists etcdSvcW (GF := GF) Γ none mid
      iapply grpcServeTok_at
      iunfold grpcServeTokAt
      iexists c, svcs
      isplitl [Hnew]; · iexact Hnew
      isplitl [Hlis]; · iexact Hlis
      isplitr; · ipureintro; exact Hnd
      isplitr; · ileft; ipureintro; exact Hfit
      isplitr
      · iexists inferInstance, π, σ
        iexact Hga
      iexact Hsv
    itrivial
  iapply HΦ
  ipureintro; trivial

end proof

end etcd_dist
end EtcdGrove
end Perennial
