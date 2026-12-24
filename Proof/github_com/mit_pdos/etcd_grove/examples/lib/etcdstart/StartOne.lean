/-
**The one member of a new cluster started from its named premises** (2026-11-23,
`notes/putget-dist-plan.md` section 10). Lean-first (no Rocq counterpart).

`wp_StartServer1`: `StartServer.spec` (a hypothesis, as `Start.lean`'s `wp_Start_built`) at the one-member
cluster of member `id`, from what a one-member program holds: the member's named Iris premises
(`premises`, `OneMember.lean`: `bootstrap`'s contract, `proto.Marshal`'s at the bootstrap log, the raft
wrapper's), its start bundle with its peer address and no client address (`memberStartRes name ⟨some peer, none⟩`:
`ETCD_VERIFY` off, its data directory and WAL area fresh, its peer address free: lease 7(b) Phase B (A)), the logger, the main thread's token, `context`'s `closedchan`. Inside, the
ghost state `NewServer` takes (`alloc1`) and the one-member directory of the peer URL `http://peer`. The
result: an error with the token, or the member started (`memberUp`) with the KV state of the bootstrap log
(`etcdKV`, what a client's invariant is allocated from: `client.putGetInv_alloc_log`).

The in-process putget's `Main` (`examples/etcd/putget`) and `putget_safe`'s member (`examples/etcd/dist/putget`,
`Member`) start their member this way.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartServer
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.OneMember

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section bundle
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The start bundle of a member that listens on no address** (`memberStartRes_intro` at one member and
no address): `ETCD_VERIFY` off and its WAL area and data directory fresh (since 2026-11-24 no
`dataDirFresh`: `bootstrap`'s slot no longer takes it); and the program's start is over (`startOver`, 2026-12-24). -/
theorem memberStartRes_one (n : GoString) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir n) ∗ startOver ⊢
      memberStartRes (GF := GF) n {} := memberStartRes_areas n

end bundle

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

set_option maxHeartbeats 800000 in
/-- See the file header. -/
theorem wp_StartServer1 (wp_StartServer : StartServer.spec (GF := GF) (hG := hG))
    -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s spec
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG))
    (hne : mvcc.api.names_nonempty.law)
    (N : Nat) (name peer client : GoString) (lg : Loc) (id : w64) (ctxs : List (List w8))
    (boot : List LogEntry) (Hbf : BootFacts id ctxs boot)
    (hpl : types.plainPeerURL (go!"http://" ++ peer)) (hu : utf8Valid name) (hn : name.length ≤ 200)
    (hpf : addrFits peer) (hcf : addrFits client)
    (Htb : threadBound GF ≤ 2 ^ 28) (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (HrbN : receiptBound GF ≤ N + 1) (HwbN : N + 7 + bootWB ≤ backend.wbInit)
    (Hbuq : apply.backendUnderQuota) (Hdbo : storage.diskOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
        zapLoggerOk lg ∗ threadTok ∗ premises (GF := GF) name peer client N id ctxs boot ∗
        context.isClosedchanInit ∗ memberStartRes (GF := GF) name ⟨some peer, none⟩ }}
      (App (App (App (App
        (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartServer))
        (Val #name)) (Val #peer)) (Val #client)) (Val #lg))
    {{ (s : Loc) (err : GoInterface), RET (PairV #s #err);
        (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γn : NetNames GF),
          -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction (`alloc1_falseW`)
          kvWlIs ρ.kv none ∗
          memberUp s ρ E₀ lg γn id ∗
          etcdKV ρ.rd.kv (kvStateOf (kvModel ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))))) }} := by
  iintro %Φ ⟨#Hpkg, #Hlgz, Htok, #Hprem, #Hcci, Hstart⟩ HΦ
  iunfold premises at Hprem
  icases Hprem with #Hboot
  -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s bytes at the
  -- bootstrap log's conf changes, from its trust-boundary spec and the log's bytes (`Hbf.wire`)
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec wp_MarshalBoot _ _ _ Hbf.wire $$ Hpp
  ihave #Hb := bootPremise_of N [id] (LogEntry.toEntries boot 0) ctxs (dir1 peer id) name name
      (urls1 name peer client) id (cfgOk name name) (urls1 name peer client)
      (fun _ h => h) (fun _ h => h) $$ Hboot
  -- the ghost state `NewServer` takes (`alloc1`)
  have hblen0 : boot.length = 1 := by rw [Hbf.boot.1]; rfl
  icases memberStartRes_over _ _ $$ Hstart with ⟨#Hover, Hstart⟩
  imod (alloc1_falseW hne id ctxs boot Hbf (dir1 peer id) (dirOne_member id _)
      (by omega) (by omega)) $$ Hover Hmarsh
    with ⟨%γ, %ρ, %E₀, %Φs, %γn, #Hpin, %Hal, Hmb, #Hnet, Hetcd⟩
  obtain ⟨hvs, hrule, hboot, hγn1, hγn2, hlog⟩ := Hal
  have hblen : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen0]
  -- the one-member directory is well formed
  have Hdirok : netDirOk (dir1 peer id) :=
    dirOne_ok id _ (by intro h; apply Hbf.idLow; rw [h]; decide) hpl
  -- (lease 7(b) Phase B (A)) the peer address reserved for the network's raft protocol (`peerAddrsOk γn`), not
  -- listened on: the start bundle is the fresh bundle at the network `γn`
  imod (memberStartRes_fresh1 _ peer _ γn id (by rw [hγn2]; rfl)) $$ Hstart with Hfresh
  wp_apply (wp_StartServer N name peer client lg (LogEntry.toEntries boot 0) ctxs (dir1 peer id) id γ
      ρ E₀ Φs γn .none Htb Hrb48 HrbN HwbN hvs hrule hboot hblen hγn1 hγn2 Hdirok
      (by simp [dir1, dirOne]) (rafthttp.bootCfg_dirOne id _) hu hn hpf hcf Hbuq Hdbo)
    $$ [Htok Hmb Hfresh] as %srv %err Hr
  · iframe; iframe #
  rw [kvModelSt_boot _ (fun _ _ => True) _ _ (srvBootLogOk_of_BootLog _ _ _ Hbf.boot)]
  iapply HΦ
  icases Hr with (⟨%Herr, Htok⟩ | ⟨%Herr, Hup, -⟩)
  · ileft; iframe Htok; ipureintro; exact Herr
  · iright
    isplitr
    · ipureintro; exact Herr
    iexists ρ, E₀, γn
    iframe; iframe #

end proof

end etcdstart
end EtcdGrove
end Perennial
