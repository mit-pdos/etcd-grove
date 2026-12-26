/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/txnlin/Main.lean` (over the examples' shared
start since 2026-10-22, D33). Lean-first (no Rocq counterpart).

The server's start is putget's `Main`'s (`Proof/.../putget/Main.lean`), at `linkvtxn`'s
configuration: `Main`'s premises in the shared start's form (`etcdstart.bootPremise_of`); the ghost
state `NewServer` takes (`etcdstart.alloc1`);
`etcdstart.StartServer`; `etcdstart.Serve` with the ghost step `etcdstart.kv_servedNR_go0` (etcd's KV
calls registered at the address, flagged never refusing: #92, 2026-12-17, until then from an axiom);
`etcdstart.NewClient` (etcd's default configuration; `clientWriteOnce` from the flags, D29). Then the instance's
invariant at the server's start store (`linkvInv_alloc_boot`: the bootstrap log changes no KV
state) and `Check(cli, clients, ops, 0)`, which returns `Ok` (`timeout = 0`), so the panic on
`Illegal` is not taken. Every step's error ends `Main` with `Unknown`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Main
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Check
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Boot
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.KvCliNew
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartServer
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served
public import Proof.go_etcd_io.etcd.client.v3.ClientPutGet
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServedLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Assumptions]

set_option maxHeartbeats 800000 in
theorem Main.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_StartServer : etcdstart.StartServer.spec (GF := GF) (hG := hG))
    (wp_Serve : etcdstart.Serve.spec (GF := GF) (hG := hG))
    (wp_NewClient : etcdstart.NewClient.spec (GF := GF) (hG := hG))
    (wp_Check : Check.spec (GF := GF) (hG := hG))
    (hne : mvcc.api.names_nonempty.law)
    -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s spec at a boot conf change
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG)) :
    Main.spec (GF := GF) (hG := hG) := by
  intro N id ctxs boot clients ops Hbf Htb HLv Hrb48 HrbN HwbN Hbuq Hrf Hdbo Hms hAs
    H0 H31 Hops Hmul
  wp_start as ⟨Hstart, Htok, #Hprem⟩
  -- (hub step 7) the client address's listen right, out of the member's start bundle (to `Serve`)
  icases etcdstart.memberStartRes_client _ _ _ rfl $$ Hstart with ⟨Haddr, Hstart⟩
  iunfold premises at Hprem
  iunfold etcdstart.premises at Hprem
  icases Hprem with #Hboot
  -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s bytes at the
  -- bootstrap log's conf changes, from its trust-boundary spec and the log's bytes (`Hbf.wire`)
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec wp_MarshalBoot _ _ _ Hbf.wire $$ Hpp
  -- `Main`'s premises in the shared start's form
  ihave #Hb := etcdstart.bootPremise_of N [id] (LogEntry.toEntries boot 0) ctxs (linkvtxnDir id) go!"linkvtxn" go!"linkvtxn"
      (etcdstart.urls1 go!"linkvtxn" go!"127.0.0.1:23806" go!"127.0.0.1:23796") id cfgOk urlsOk
      (fun _ h => h)
      (fun _ h => h) $$ Hboot
  -- `context`'s `closedchan`, from its package's fact
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  -- the imports' package facts
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlgz
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hlgz
  (try wp_auto)
  -- the ghost state `NewServer` takes (`alloc1`)
  have hblen0 : boot.length = 1 := by rw [Hbf.boot.1]; rfl
  icases etcdstart.memberStartRes_over _ _ $$ Hstart with ⟨#Hover, Hstart⟩
  imod (etcdstart.alloc1_falseW hne id ctxs boot Hbf (linkvtxnDir id) (dirOne_member id _)
      (by omega) (by omega)) $$ Hover Hmarsh
    with ⟨%γ, %ρ, %E₀, %Φs, %γn, #Hpin, %Hal, Hmb, #Hnet, Hetcd⟩
  obtain ⟨hvs, hrule, hboot, hγn1, hγn2, hlog, -⟩ := Hal
  have hblen : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen0]
  -- `StartServer("linkvtxn", "127.0.0.1:23806", clientAddr, lg)`
  -- (2026-10-24, rafthttp stage 6d) the one-member directory is well formed
  have Hdirok : netDirOk (linkvtxnDir id) :=
    dirOne_ok id _ (by intro h; apply Hbf.idLow; rw [h]; decide) (by decide)
  -- (lease 7(b) Phase B (A)) the peer address reserved for the network's raft protocol (`peerAddrsOk γn`), not
  -- listened on: the start bundle is the fresh bundle at the network `γn`
  imod (etcdstart.memberStartRes_fresh1 _ go!"127.0.0.1:23806" _ γn id (by rw [hγn2]; rfl)) $$ Hstart with Hfresh
  wp_apply (wp_StartServer N go!"linkvtxn" go!"127.0.0.1:23806" go!"127.0.0.1:23796" lg (LogEntry.toEntries boot 0) ctxs
      (linkvtxnDir id) id γ ρ E₀ Φs γn .none Htb Hrb48 HrbN HwbN hvs
      hrule hboot hblen hγn1 hγn2 Hdirok
      (by simp [linkvtxnDir, etcdstart.dir1, dirOne]) (rafthttp.bootCfg_dirOne id _) (by decide) (by decide) (by decide) (by decide) Hbuq Hdbo) $$ [Htok Hmb Hfresh]
    as %srv %err Hr
  · iframe; iframe #
  icases Hr with (⟨%Herr, -⟩ | ⟨%Herr, Hup, -⟩)
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    simp only [github_com.anishathalye.porcupine.Unknown]
    wp_auto
    iapply HΦ; ipureintro; right; rfl
  subst Herr
  wp_auto
  icases etcdstart.memberUp_cca _ _ _ _ _ _ _ $$ Hup with ⟨Hup, #Hcca⟩
  icases etcdstart.memberUp_served _ _ _ _ _ _ _ $$ Hup with ⟨%E, %cfg, %γw, %HEc, #Hreq, #Hrd, #Hlb,
    #Hsf, Hgo, Hlg3, Hbemu, #Hwb, Hstk, -, -⟩
  obtain ⟨HEa, Hau, ⟨γa, HEm⟩, HElg, HEtr, HEw, HEmto⟩ := HEc
  have HEany : E.authMode ≠ .any := by rw [HEm]; exact nofun
  ihave #HpinM := kvWlIsM_none ρ.kv.au ρ.kv $$ Hpin
  -- `Serve(s, clientAddr)`: etcd's KV calls registered at the address, (D29, #92) flagged never
  -- refusing (authentication off, the TLS fallback off)
  haveI := Hms
  ihave #HzlgC : zapLoggerOk cfg.Logger' $$ []
  · rw [HElg]; iexact Hlgz
  wp_apply (wp_Serve srv go!"127.0.0.1:23796" E { ρ with wait := γw } ρ.rd none cfg
      (fun cid mid _ => iprop(etcdstart.etcdKVAt go!"127.0.0.1:23796" E { ρ with wait := γw } ρ.rd cid mid ∗
        srvGoRes srv ∗ EtcdGrove.etcdKVNRAt go!"127.0.0.1:23796")))
    $$ [Haddr Hlg3 Hbemu Hgo Hstk] as %serr Hs
  · iframe; iframe #
    isplitr
    · ipureintro; exact ⟨HEtr, HEw, Hms, Hbuq, HEany, Htb, HEmto⟩
    iintro %gs %lis %cid %mid %R Hg
    ihave Hg := etcdstart.grpcUpM_false _ _ _ _ _ _ _ _ _ _ $$ Hg
    -- (#92) etcd's KV calls registered at the address, flagged never refusing (`kv_servedNR_go0`:
    -- the member's TLS fallback off, `memberUp_cca`)
    imod (etcdstart.kv_servedNR_go0 srv E { ρ with wait := γw } ρ.rd gs lis go!"127.0.0.1:23796" cid mid R Hrb48 Hrf rfl HLv Hau)
      $$ [Hg Hstk] with ⟨Hserv, #Hkv, #Hnr, Hgo⟩
    · iframe; iframe #
    imodintro
    iframe Hserv Hkv Hgo Hnr
  icases Hs with (%Hserr | ⟨%Hserr, %cid, %mid, %R, #Hkv, Hgo, #Hnr⟩)
  · cases serr with
    | nil => exact absurd rfl Hserr
    | ok ei => ?_
    simp only [github_com.anishathalye.porcupine.Unknown]
    wp_auto
    iapply HΦ; ipureintro; right; rfl
  subst Hserr
  wp_auto
  iunfold etcdstart.etcdKVAt at Hkv
  icases Hkv with ⟨#HPut, #HRange, #HDel, #HTxn, #HCmp⟩
  -- `NewClient(clientAddr, lg)` (etcd's default client configuration, its default retries)
  icases etcdstart.srvGoRes_level0 srv $$ Hgo with ⟨Hlt, -⟩
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the start is over
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Pgrpc Hover with #Htracing
  wp_apply (wp_NewClient go!"127.0.0.1:23796" lg
      (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23796" [] null null [] null default)
      (by unfold plainEndpoint; decide) (by omega)) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    simp only [github_com.anishathalye.porcupine.Unknown]
    wp_auto
    iapply HΦ; ipureintro; right; rfl
  subst Hcerr
  wp_auto
  -- (D29) a write sent at most once: the member is refusal-free
  ihave #Hwo : client.clientWriteOnce (GF := GF) cl [go!"127.0.0.1:23796"] $$ []
  · iunfold client.clientWriteOnce
    iapply client.etcdKVNRAt_kvWriteNR $$ Hnr
  -- the instance's invariant, at the server's start store (empty)
  imod (linkvInv_alloc_boot ρ.rd.kv hlog (fun _ _ => True) [id] (LogEntry.toEntries boot 0) (srvBootLogOk_of_BootLog _ _ _ Hbf.boot) ⊤) $$ Hetcd
    with ⟨%γl, #Hlinv, Hst⟩
  -- (kvscw-tw20) the client is a KV client of the member's KV names (`kvCli_of_newClient`)
  ihave ⟨%api, #Hkvc⟩ := (kvCli_of_newClient cl [(⟨go!"127.0.0.1:23796", E, ρ.rd, cid, mid⟩ : client.SrvAt GF)]
      [go!"127.0.0.1:23796"]
      (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23796" [] null null [] null default)
      ρ.rd.kv rfl
      (fun _ hx => by simp only [List.mem_singleton] at hx; subst hx; exact kvSame_refl _)
      (by omega)) $$ []
  · iframe #
    iapply BigSepL.bigSepL_singleton.2
    iunfold client.kvRegsAt
    iframe #
  -- `Check(cli, clients, ops, 0)`
  wp_apply (wp_Check γl cl api ρ.rd.kv clients ops (W64 0) hAs
      (by omega) H0 H31 Hops Hmul) $$ [Hst] as %r %Hr
  · iframe; iframe #
  obtain ⟨-, Hok⟩ := Hr
  have Hok : r = go!"Ok" := Hok (by decide)
  subst Hok
  wp_auto
  iapply HΦ; ipureintro; left; rfl

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
