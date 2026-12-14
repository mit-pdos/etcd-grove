/- Lean-first (no Rocq counterpart).

`etcdserver.NewServer` on a member machine of a distributed deployment: a theorem from the in-process
`NewServer.specGAtA` (#84 S4, 2026-12-04; until then an interim trust-boundary axiom, `notes/etcd-dist-plan.md`,
"Interim transport", `notes/net-http-multimachine-axioms.md` §1.7).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDistX
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics clockExt]

/-- **`NewServer(cfg)` on a member machine** (the spec's file header says what differs from `NewServer.specGAtA`):
`NewServer.specGAtA` (the hypothesis `hNS`, linked by `server/AdequacyMember.lean` with `wp_NewServerGAtA`) at the
frame `emp`, its fresh auth names `authNamesFreshD` read as `srvAuthNamesFresh` (`authNamesFreshD_iff_srv`) and
`bootstrap`'s contract with the empty frame (`bootstrapContractF_of`). (#84 S4, 2026-12-04: until then an axiom over
the opaque peer protocols `httpPeerSvc`; the network is now the in-process spec's, `netHttpOk γn id`, which a member
builds from the start's peer address facts, `netHttpOk_of_facts`.) -/
theorem NewServer_dist.wp_proofX (NX : Prop)
    (hNS : NewServer.specGAtAX (GF := GF) (hG := hG) NX)
    [π : NetProtoGS] (on : Bool) :
    NewServer.specG_distX (GF := GF) (hG := hG) on NX := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γa γl H1 H2 H3 H4 H5 Hau H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H27x H28 H29 H30
  subst Hau
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded as Hpre
  iapply (hNS cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa iprop(emp) H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H27x H28 H29 H30) $$ [Hpre]
  · iNamed Hpre
    isplitl [Hγa]
    · iapply (authNamesFreshD_iff_srv γa).1
      iexact Hγa
    isplitl [Hlslot]
    · iexact Hlslot
    iframe Hpkg Htok Hfg Hlcp
    isplitr
    · iapply (bootstrapContractF_of iprop(emp) cfg U γ id ctxs N dir)
      iexact Hboot
    isplitr
    · iempintro
    iframe Hzlg Hvoff Hcfgro Hrauth Hwdf Hnboot Hsrl Hidc Hpfxi Hidk HNZ0 Hpmint Hrdctx Hids Hwtok Hsp Hkvs Hcok Hrev Hrd Hlw
    iframe Hkvinv Hktie Hnet Hpao Hsdir Hcci
    iframe %Hγn
    iframe %Hsloc
    iframe %Hbuq
    iframe %Hdisk
    ipureintro; exact Hmmap
  iintro !> %srv %err ⟨-, Hpost⟩
  iapply HΦ
  icases Hpost with (Hfail | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, Hrest⟩)
  · ileft; iexact Hfail
  iright
  isplitr
  · ipureintro; exact Herr
  isplitl [Htok]
  · iexact Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ
  isplitr
  · ipureintro; exact ⟨HE.1, rfl, HE.2.1, HE.2.2⟩
  iexact Hrest


/-- **`NewServer_dist.wp_proofX` at the default `NX`** (`lease.leasesNoExpiry`): `NewServer.specG_dist`, the
lessor's no-expiry premise by `Or.inl`. -/
theorem NewServer_dist.wp_proof
    (hNS : NewServer.specGAtAX (GF := GF) (hG := hG))
    [π : NetProtoGS] (on : Bool) :
    NewServer.specG_dist (GF := GF) (hG := hG) on := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γa γl H1 H2 H3 H4 H5 Hau H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  exact NewServer_dist.wp_proofX _ hNS on cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γa γl H1 H2 H3 H4 H5 Hau H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 Or.inl H28 H29 H30

end proof

end etcd_dist
end EtcdGrove
end Perennial

end
