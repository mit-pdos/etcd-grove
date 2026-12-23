/- Lean-first (no Rocq counterpart).

# `etcd/dist/putget`: the proof skeleton of `putget_safe` (`notes/putget-dist-plan.md`, section 5)

**`putget_safe`** (`theorem putget_safe : putget_safe.spec`): `putget_safe_of_boot` proves the statement from
one named hypothesis, `PutgetBoot`, which `putget_safe` discharges over the interim cross-machine axioms
(below). No `sorry`, no hypothesis left. The bridge from one WP per machine to `Robust []` is proved
(`Net.robust_of_distBootIT`, `Net/Statement/DistBridgeExts.lean`, over any list of extensions with the net
extension, through Perennial's `goose_dist_adequacy_below`: the statement's thread bound `putgetThreads`
is each machine's `threadBound`, independent of the receipts), with the interpretations' initial-state conditions from the statement's `FsInit` premises
(`etcdNetExts_initP`).

`PutgetBoot`: at the statement's premises (and the addresses valid, from `DistDeploy`), the start update
from the two addresses unset to a share per machine, each machine's boot program safe from its share and
its whole start (`DistBootWpST putgetThreads putgetSteps`: its files' and listeners' start resources, its
main thread's token, the logic's bounds: at most `2 ^ 48` receipts, the member's ceiling, and the thread
bound `putgetThreads`, which also gives the served member's `srvLevels`; the bridge `robust_of_distBootIT`
runs an execution of `n` steps at `n + 1` receipts). Over the interim cross-machine axioms
(`notes/putget-dist-plan.md` §12; `etcd/dist/S2Interim.lean`'s table `etcdSvc`, defined
since #84 part 2 TTL, 2026-12-07, and `Serve_dist`, an axiom until 2026-12-19, since the theorem
`Serve_dist.wp_proof_lit`; the network model is closed-world, only the deployment's programs listen at its peer
addresses, which `Serve_dist.wp_proof` rests on through `EtcdServer.leaseTimeToLive.implOk_peerProto`, narrow R1,
2026-12-21, where it once took the explicit premise `leasePeersOk`), `putget_safe` discharges it:
* the start (`putget_shares`, proved): the one-member cluster's allocation (`etcdstart.clusterAllocN`), which
  fixes the cluster's view `c.view` (O1 option B, `notes/etcd-dist-plan.md` §18.3), the client's putget
  invariant from its `etcdKV` (`putGetInvK_alloc`), the client address set at the view
  (`etcdAddr_set`), the member's and the client's shares (`Defs.lean`);
* the member's boot (`member_boot`, `AdequacyMember.lean`, proved): the in-process `Main.wp_proof`'s first
  half from the member's slice (`etcd_dist.wp_StartServer1_slice`), `Serve` on a member machine at the view
  (`Serve_dist`), from the statement's `EtcdVerifyOff` (`HEnv`) and the machine's own
  start (its files' fresh areas; the metric IDs' registration rights allocated by each machine's boot,
  prom-registry);
* the client's boot (`client_boot`, `AdequacyClient.lean`, proved): the in-process second half, its
  `Put` and `Get` at the view (`ClientCalls.lean`: the client's `kv.Put.spec`/`kv.Get.spec` at the client's
  `isKv` of the auth-off view, stage B′).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.TopLevelRobustness
public import Net.Statement.DistBridgeExts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.AdequacyMember
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.AdequacyClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.EnvTransfer

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Perennial
namespace EtcdGrove
namespace etcd_putget_dist

open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock

/-- **The addresses the start sets**: the peer address if the member's check passes (`AddrOk` of both,
distinct), the client address if the client's does; distinct and valid by construction
(`startAddrs_nodup`, `startAddrs_ok`), what the bridge needs to hand out their `addrUnset`. -/
def startAddrs (peer client : GoString) : List GoString :=
  (if Net.addrOk peer = true ∧ Net.addrOk client = true ∧ peer ≠ client then [peer] else []) ++
    (if Net.addrOk client = true then [client] else [])

theorem startAddrs_nodup (peer client : GoString) : (startAddrs peer client).Nodup := by
  unfold startAddrs
  split <;> split <;> simp_all

theorem startAddrs_ok (peer client : GoString) : ∀ a ∈ startAddrs peer client, Net.addrOk a = true := by
  intro a ha
  simp only [startAddrs, List.mem_append] at ha
  rcases ha with ha | ha
  · split at ha
    · rename_i h; simp only [List.mem_singleton] at ha; subst ha; exact h.1
    · simp at ha
  · split at ha
    · rename_i h; simp only [List.mem_singleton] at ha; subst ha; exact h
    · simp at ha

/-- **The two machines' boot WPs** (see the file header): at `putget_safe.spec`'s premises, the start
update from the deployment's addresses unset to a share per machine from which its boot program is safe.
The member's and the client's proofs (`member_boot`, `client_boot`). -/
def PutgetBoot : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Assumptions]
    [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.fmt.Assumptions] [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (peer client : GoString)
    (id : w64) (ctxs : List (List w8)) (boot : List LogEntry) (_Hbf : etcdstart.BootFacts id ctxs boot)
    (_Hbuq : apply.backendUnderQuota) (_Hrf : grpcRepliesFit)
    (_Hdbo : storage.diskOk)
    (_Hbg : etcdstart.BootGo1 name peer client id ctxs boot) (_Hfips : crypto.fips140.GodebugFips140Off)
    (σm σc : state) (_Hm : MemberFiles σm) (_Hc : ClientFiles σc)
    (_Hlp : peer.length + 1 < 2 ^ 63) (_Hlc : client.length + 1 < 2 ^ 63)
    (_HEnv : (extLocal Fs.fsExt σm.world).env go!"ETCD_VERIFY" = go!"")
    (_HProxy : ∀ k ∈ [go!"HTTP_PROXY", go!"http_proxy", go!"HTTPS_PROXY", go!"https_proxy"],
      (extLocal Fs.fsExt σm.world).env k = go!"")
    (_Hbinlog : ∀ σ ∈ [σm, σc], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!""),
    ∀ [GooseGlobalGS .hasLC putgetGF], receiptBound putgetGF ≤ putgetSteps →
      ⊢ ([∗list] a ∈ startAddrs peer client, Net.addrUnset a) ={⊤}=∗
        ∃ Ps : Nat → IProp putgetGF,
          ⌜∀ (i : Nat) (m : Expr × state), (system peer client σm σc)[i]? = some m →
            Net.DistBootWpST putgetThreads putgetSteps m.1 m.2 (Ps i)⌝ ∗
          [∗list] i ↦ _m ∈ system peer client σm σc, Ps i

/-- **`putget_safe` from the two machines' boot WPs** (see the file header), by the all-stable bridge
over `etcdNetExts` with `Robust`'s thread bound (`Net.robust_of_distBootIT`), with each machine's `FsInit` from the statement. -/
theorem putget_safe_of_boot (HS : PutgetBoot) : putget_safe.spec := by
  intro _ _ _ _ peer client id ctxs boot Hbf Hbuq Hrf Hdbo Hbg Hfips σm σc g
    Hm Hc Hlp Hlc HEnv HProxy Hbinlog
  refine etcdNetExts_robust_stall ?_
  refine Net.robust_of_distBootIT (GF := putgetGF) (startAddrs peer client) (system peer client σm σc) g
    putgetThreads putgetSteps ?_
    (fun hb => HS peer client id ctxs boot Hbf Hbuq Hrf Hdbo Hbg Hfips σm σc Hm Hc
      Hlp Hlc HEnv HProxy Hbinlog hb) (startAddrs_nodup peer client) (startAddrs_ok peer client)
  refine etcdNetExts_initP g _ ?_
  intro m hm
  simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Hm.1
  · exact Hc

/-! ## Over the interim cross-machine axioms (`notes/putget-dist-plan.md` §12) -/

section start
variable [GoGlobalContext] [lctx : GoLocalContext] [go.Semantics]
  [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The client address set at the view `Γ`, once the client's check passes, and the peer address set to the
cluster's raft protocol, once the member's check passes** (persistent): the addresses the start sets (`startAddrs`)
include the client's exactly when its check passes, and then `etcdAddr_set` spends its `addrUnset`; they include
the peer's exactly when the member's check passes, and then `peerAddrG_set` spends its `addrUnset` (nothing listens
there; the member may dial it, a lease renewal forwarded to itself). -/
theorem putget_addr [G : GooseGlobalGS .hasLC putgetGF] [π : NetProtoGS]
    (peer client : GoString) (Γ : etcd_dist.DistView) (id : w64) (gr : GName)
    (dir : w64 → List GoString) (γ : SrvRaft) (γk : KVNames) :
    ⊢ regCtx -∗ ([∗list] a ∈ startAddrs peer client, addrUnset a) ={⊤}=∗
      □ (⌜Net.addrOk client = true⌝ -∗ etcd_dist.etcdAddrAt (GF := putgetGF) client Γ id) ∗
      □ (⌜Net.addrOk peer = true ∧ Net.addrOk client = true ∧ peer ≠ client⌝ -∗
          etcd_dist.peerAddrG (Gg := G) gr dir γ γk peer) := by
  by_cases hg : Net.addrOk peer = true ∧ Net.addrOk client = true ∧ peer ≠ client
  · have hc := hg.2.1
    simp only [startAddrs, if_pos hg, if_pos hc, List.singleton_append]
    iintro #Hreg ⟨Hp, Hcl, -⟩
    imod (etcd_dist.etcdAddr_set ⊤ client Γ id) $$ Hreg Hcl with #Ha
    imod (etcd_dist.peerAddrG_set ⊤ gr dir γ γk peer) $$ Hreg Hp with #Hpg
    imodintro
    isplitl
    · imodintro
      iintro -
      iexact Ha
    · imodintro
      iintro -
      iexact Hpg
  by_cases hc : Net.addrOk client = true
  · simp only [startAddrs, if_neg hg, if_pos hc, List.nil_append, BigSepL.bigSepL_cons,
      BigSepL.bigSepL_nil]
    iintro #Hreg ⟨Hcl, -⟩
    imod (etcd_dist.etcdAddr_set ⊤ client Γ id) $$ Hreg Hcl with #Ha
    imodintro
    isplitl
    · imodintro
      iintro -
      iexact Ha
    · imodintro
      iintro %h
      exact absurd h hg
  · have hg' : ¬(Net.addrOk peer = true ∧ Net.addrOk client = true ∧ peer ≠ client) :=
      fun h => hc h.2.1
    simp only [startAddrs, if_neg hg', if_neg hc, List.nil_append, BigSepL.bigSepL_nil]
    iintro - -
    imodintro
    isplitl
    · imodintro
      iintro %h
      exact absurd h hc
    · imodintro
      iintro %h
      exact absurd h hg'

/-- **The deployment's start, at the addresses that pass the programs' checks** (`startAddrs`; #24's §1.3
steps 1-4 over the interim vocabulary, O1 option B): the one-member cluster's allocation
(`etcdstart.clusterAllocN` at `[id]`, lease mode `none`, no compaction), whose names `c` fix the view
`c.view`; the client's putget invariant from the cluster's `etcdKV` (`putGetInvK_alloc`); the shares,
each owed only once its machine's check passes (`memberShareIf`, `clientShareIf`), with the client
address set at the view once the client's check passes (`putget_addr`). -/
theorem putget_shares [G : GooseGlobalGS .hasLC putgetGF] [π : NetProtoGS]
    (peer client : GoString) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbf : etcdstart.BootFacts id ctxs boot) (hb : receiptBound putgetGF ≤ putgetSteps) :
    ⊢ regCtx -∗ ([∗list] a ∈ startAddrs peer client, addrUnset a) ={⊤}=∗
      ∃ c : etcd_dist.ClusterNames, memberShareIf (GF := putgetGF) peer client c ctxs boot id ∗
        clientShareIf (GF := putgetGF) client c.view id := by
  have hblen0 : boot.length = 1 := by rw [Hbf.boot.1]; rfl
  have hb' : receiptBound putgetGF ≤ 2 ^ 48 := hb
  iintro #Hreg Hs
  -- (#90 pg26, S7a) the lease mode `none`: no clock mirror to give
  ihave #Htie := leasetiming.clockTieXc_nonRev (GF := putgetGF) .none (fun h => nomatch h) 0
  imod (etcdstart.clusterAllocNC (GF := putgetGF) [id] [id] (List.Perm.refl _) id
      (List.mem_singleton_self id) ctxs boot Hbf (by omega) (by omega) .none (fun h => nomatch h) 0 false
      (fun h => nomatch h) 0 {}) $$ Htie
    with ⟨%γ, %γk, %issued, %cnt, %wn, %fs, %gen, %idx, %cok, %rev, %reg, -, -, %Hlt, %Hγ, #Hf, Hsl, Hspr, Hetcd⟩
  try isimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at Hetcd
  icases BigSepL.bigSepL_cons.1 $$ Hsl with ⟨Hsl, -⟩
  -- (#90 pg13) the member's registration right, carried in its slice (`memberSliceOf`)
  icases BigSepL.bigSepL_cons.1 $$ Hspr with ⟨Hspr, -⟩
  -- (F7 step 2) the member's lessor and auth names, which its start makes its lessor at
  imod (lease.lessorSlot_alloc (GF := putgetGF) ⊤ []) with ⟨%γl, -, Hl, #Hslot⟩
  imod (etcd_dist.authNamesFreshG_alloc (GF := putgetGF)) with ⟨%γa, Ha⟩
  -- the client's invariant, from the cluster's `etcdKV`
  imod (putGetInvK_alloc (GF := putgetGF) γk (kvModelSt γk (bootEntries (LogEntry.toEntries boot 0)))
      go!"k" go!"v") $$ Hetcd with ⟨%γf, #Hinv⟩
  -- the cluster's stream registry, and the member's peer address set to its raft protocol
  imod (etcd_dist.peerRegInv_alloc (Gg := G) ⊤) with ⟨%gr, #Hgr⟩
  imod (putget_addr peer client
      (etcd_dist.ClusterNames.view ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, fun _ => γl,
        fun _ => γa, 0, etcd_dist.ClusterNames.frNone, etcd_dist.ClusterNames.frNone⟩) id gr (etcdstart.dir1 peer id) { γ with reg := reg id } γk)
    $$ Hreg Hs with ⟨#Ha', #Hpg'⟩
  imodintro
  iexists ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, fun _ => γl,
        fun _ => γa, 0, etcd_dist.ClusterNames.frNone, etcd_dist.ClusterNames.frNone⟩
  iunfold memberShareIf
  iunfold clientShareIf
  isplitl [Hsl Hspr Hl Ha]
  · iintro %hg
    ihave #Hat := Ha' $$ %hg.2.1
    iunfold memberShare
    isplitr
    · ipureintro
      -- (#90 pg4) with the cluster's lease timing constants (`ClusterOk`'s `kvLtOk`)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := Hγ
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, etcdstart.kvLtOk_of_eq Hlt⟩
    simp only [etcd_dist.memberSliceOf]
    iframe Hsl Hspr
    iframe #
    ihave #Hpg := Hpg' $$ %hg
    isplitl [Hl Ha]
    · iunfold etcd_dist.memberNamesShare
      iframe Hl Ha
      iexact Hslot
    iexact Hpg
  · iintro %hc
    ihave #Hat := Ha' $$ %hc
    iunfold clientShare
    isplitl
    · iexact Hat
    isplitr
    · ipureintro; rfl
    iexists γf
    rw [show (etcd_dist.ClusterNames.view ⟨γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg, fun _ => γl,
        fun _ => γa, 0, etcd_dist.ClusterNames.frNone, etcd_dist.ClusterNames.frNone⟩).kv = γk
      from rfl]
    iexact Hinv

end start

/-- **`putget_safe`** (see the file header): the start is proved (`putget_shares`), the member's boot is
proved (`member_boot`), the client's boot is proved (`client_boot`), the bridge is proved
(`putget_safe_of_boot`); the cross-machine steps are the interim axioms of `notes/putget-dist-plan.md` §12 and
`notes/etcd-dist-plan.md` §18 (the table `etcd_dist.etcdSvc`, defined, and
`Serve_dist`; the start law `etcdAddr_set` proved over grpc's `grpc_addr_set` since the S2 interface switch;
the client's `Put`/`Get` by the client's specs since stage B′). -/
theorem putget_safe : putget_safe.spec := by
  refine putget_safe_of_boot ?_
  intro _ _ _ _ _ _ _ peer client id ctxs boot Hbf Hbuq Hrf Hdbo Hbg Hfips σm σc
    Hm Hc Hlp Hlc HEnv HProxy Hbinlog G hb
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  imod putget_shares peer client id ctxs boot Hbf hb $$ Hreg Hs with ⟨%c, Hms, Hcs⟩
  imodintro
  iexists (fun i => if i = 0 then memberShareIf (GF := putgetGF) peer client c ctxs boot id
    else clientShareIf (GF := putgetGF) client c.view id)
  isplitr
  · ipureintro
    intro i m hm
    match i, hm with
    | 0, hm =>
      simp only [system, List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
      exact member_boot peer client Hlp Hlc id ctxs boot Hbf Hbuq Hrf Hdbo Hbg Hfips σm Hm HEnv
        (Hbinlog σm (by simp)) HProxy c
    | 1, hm => simp only [system, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hm; subst hm; exact client_boot Hfips client Hlc σc (Hbinlog σc (by simp)) c.view id
    | k + 2, hm => simp [system] at hm
  simp only [system, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
  isplitl [Hms]
  · iapply (show memberShareIf (GF := putgetGF) peer client c ctxs boot id ⊢ (if (0 : Nat) = 0 then
        memberShareIf peer client c ctxs boot id
        else clientShareIf client c.view id) by
      rw [if_pos rfl])
    iexact Hms
  isplitl [Hcs]
  · iapply (show clientShareIf (GF := putgetGF) client c.view id ⊢ (if (0 : Nat) + 1 = 0 then
        memberShareIf peer client c ctxs boot id
        else clientShareIf client c.view id) by
      rw [if_neg (by decide)])
    iexact Hcs
  iempintro

end etcd_putget_dist
end EtcdGrove
end Perennial

end
