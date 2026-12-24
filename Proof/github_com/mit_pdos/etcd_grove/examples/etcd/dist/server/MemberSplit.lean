/- Lean-first (no Rocq counterpart).

# `etcd/dist/server`: lemmas of the member machine's proof (N5, `notes/etcd-dist-plan.md` §19)

What `server.MainLogger`'s proof uses besides its callees' specs:
* the facts a well-formed deployment gives of its members (`Deployment.WellFormed.idsLow`, `.peerAddrs`, the
  directory `dirD d` well formed, a member's own entry, a host of the directory a start member's peer address);
* the peer address facts of the start (`peerAddrFactsAt`) at a member's own network names `memberNet` (`peerFactAt`),
  and the member's network's HTTP side (`netHttpOk`, what `NewServer` takes) from them (`netHttpOk_of_facts`);
* **`memberBuilt_split`**: before `Start`, a built member's receiver share of `s.readych` (`srvReadyRecv`), its
  place in the network and what `http.Serve`'s request goroutines borrow (`memberPeerServeRes`) split off
  `memberBuilt`, which is left with its peer address served (`true`);
* `memberUp_req`: a started member's request view (persistent), split off `memberUp`.
No program proof here.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.DirN
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyRecv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Start
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MemberNet
public import Spec.net.ListenProto

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-! ## The deployment's members: pure facts -/

section pure
variable [GooseExts]

theorem zip_mem_getElem? {α β : Type _} : ∀ {l1 : List α} {l2 : List β} {i : Nat} {a : α} {b : β},
    l1[i]? = some a → l2[i]? = some b → (a, b) ∈ l1.zip l2
  | [], _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h2 => by simp at h2
  | x :: xs, y :: ys, 0, a, b, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp
  | x :: xs, y :: ys, i + 1, a, b, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    rw [List.zip_cons_cons]
    exact List.mem_cons_of_mem _ (zip_mem_getElem? h1 h2)

/-- Member `i`'s id, by index. -/
theorem ids_getElem? (d : Deployment) (i : Nat) (m : Member) (h : d.members[i]? = some m) :
    d.ids[i]? = some (memberId (go!"http://" ++ m.peer) d.token) := by
  simp [Deployment.ids, h]

theorem ids_getD (d : Deployment) (i : Nat) (m : Member) (h : d.members[i]? = some m) :
    d.ids.getD i (W64 0) = memberId (go!"http://" ++ m.peer) d.token := by
  simp [List.getD_eq_getElem?_getD, ids_getElem? d i m h]

theorem members_getD (d : Deployment) (i : Nat) (m : Member) (h : d.members[i]? = some m) :
    d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩ = m := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ids_length (d : Deployment) : d.ids.length = d.members.length := by
  simp [Deployment.ids]

theorem gmsD_length (d : Deployment) : (gmsD d).length = d.members.length := by
  simp [gmsD]

/-- Member `i`, with its id, among the directory's members. -/
theorem gms_zip_mem (d : Deployment) (i : Nat) (m : Member) (h : d.members[i]? = some m) :
    (gmOf m, memberId (go!"http://" ++ m.peer) d.token) ∈ (gmsD d).zip d.ids :=
  zip_mem_getElem? (by simp [gmsD, h]) (ids_getElem? d i m h)

theorem gms_peers (d : Deployment) : (gmsD d).map (·.Peer') = d.members.map (·.peer) := by
  unfold gmsD; rw [List.map_map]; rfl

theorem gms_names (d : Deployment) : (gmsD d).map (·.Name') = d.members.map (·.name) := by
  unfold gmsD; rw [List.map_map]; rfl

theorem peerOf_names (d : Deployment) : (d.members.map peerOf).map (·.Name') = d.members.map (·.name) := by
  rw [List.map_map]; rfl

/-- Member `i`'s own directory entry. -/
theorem dirD_self (d : Deployment) (hnd : d.ids.Nodup) (i : Nat) (m : Member)
    (h : d.members[i]? = some m) :
    dirD d (memberId (go!"http://" ++ m.peer) d.token) = [go!"http://" ++ m.peer] := by
  unfold dirD
  rw [etcd_putgetN.dirN_of_mem _ _ hnd _ _ (gms_zip_mem d i m h)]
  rfl

/-- **A host of the directory is the peer address of a start member with that id.** -/
theorem cmsD_of_dirD (d : Deployment) (pid : w64) (a : GoString) (h : go!"http://" ++ a ∈ dirD d pid) :
    ∃ cm ∈ cmsD d, cm.id = pid ∧ cm.peer = a := by
  rcases etcd_putgetN.dirN_cases (gmsD d) d.ids pid with hd | ⟨g, hg, hd⟩
  · unfold dirD at h; rw [hd] at h; simp at h
  · unfold dirD at h
    rw [hd, List.mem_singleton] at h
    have ha : a = g.Peer' := List.append_cancel_left h
    unfold gmsD at hg
    rw [List.zip_map_left] at hg
    obtain ⟨⟨mm, id'⟩, hmem, he⟩ := List.mem_map.1 hg
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨mm.peer, mm.client, id'⟩, List.mem_map.2 ⟨(mm, id'), hmem, rfl⟩, rfl, ?_⟩
    rw [ha]; rfl

/-- A valid member name is ASCII. -/
theorem nameOk_ascii (n : GoString) (h : typed.nameOk n = true) : asciiStr n := by
  intro b hb
  unfold typed.nameOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h.2 b hb with h | h | h | h <;> omega

/-- The members' peer addresses are among the deployment's addresses. -/
theorem peers_sublist (ms : List Member) :
    (ms.map (·.peer)).Sublist (ms.flatMap Member.addrs) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    exact List.Sublist.cons_cons m.peer (List.Sublist.cons m.client
      (ih.trans (List.sublist_append_right m.healthAddrs _)))

/-- **A well-formed deployment's members' ids have distinct, nonzero 16 low bits.** -/
theorem Deployment.WellFormed.idsLow {d : Deployment} (h : d.WellFormed) :
    (d.ids.map (fun id => uint.Z id % 2 ^ 16)).Nodup ∧ ∀ id ∈ d.ids, uint.Z id % 2 ^ 16 ≠ 0 := by
  obtain ⟨t, he, hw⟩ := h
  have e : t.ids = d.ids := by
    simp only [typed.Deployment.ids, Deployment.ids, he.1, he.2.1]
  rw [← e]
  exact ⟨hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1⟩

theorem Deployment.WellFormed.idsNodup {d : Deployment} (h : d.WellFormed) :
    d.ids.Nodup ∧ W64 0 ∉ d.ids := by
  obtain ⟨h1, h2⟩ := h.idsLow
  exact ⟨List.Pairwise.of_map _ (fun a b h e => h (by rw [e])) h1, fun h0 => h2 _ h0 (by decide)⟩

/-- **A well-formed deployment's members' peer addresses are distinct, and every member's addresses valid.** -/
theorem Deployment.WellFormed.peerAddrs {d : Deployment} (h : d.WellFormed) :
    (d.members.map (·.peer)).Nodup ∧
      ∀ m ∈ d.members, Net.addrOk m.peer = true ∧ Net.addrOk m.client = true := by
  obtain ⟨hnd, hok⟩ := h.addrs
  refine ⟨List.Nodup.sublist ((peers_sublist d.members).trans (List.sublist_append_left _ _)) hnd,
    fun m hm => ⟨hok _ ?_, hok _ ?_⟩⟩
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩)

/-- **The directory of a well-formed deployment is well formed** (`netDirOk`, `NewServer`'s premise). -/
theorem dirD_ok {d : Deployment} (h : d.WellFormed) : netDirOk (dirD d) := by
  obtain ⟨hnd, h0⟩ := h.idsNodup
  obtain ⟨hp, hok⟩ := h.peerAddrs
  refine etcd_putgetN.dirN_ok _ _ hnd h0 (by rw [gms_peers]; exact hp) (fun g hg => ?_)
  obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hg
  exact addrOk_plainPeerURL (hok mm hmm).1

/-- The directory's members are the ids. -/
theorem dirD_ne_nil {d : Deployment} (h : d.WellFormed) (f : w64) : dirD d f ≠ [] ↔ f ∈ d.ids :=
  etcd_putgetN.dirN_ne_nil _ _ (by rw [gmsD_length, ids_length]) h.idsNodup.1 f

/-- **Member `mm` advertises exactly its entry of the initial cluster** (`config.advOk`, `bootCfgRO`'s): its one peer
URL `http://Peer` (`server.go`'s `PeerURLs`), and its entry `iuOf` of the deployment's members the same (the names
distinct, `WellFormed`; `MainLogger` checks `inCluster(c)`), a valid address (`addrOk`: a canonical dotted-IPv4 `host:port`, `netutil.ipv4HostPort`). -/
theorem advOk_iuOf {d : Deployment} (Hd : d.WellFormed) (mm : Member) (hmm : mm ∈ d.members) :
    config.advOk [httpURL mm.peer] (iuOf (gmsD d) mm.name) := by
  have hnd : ((gmsD d).map (·.Name')).Nodup := by rw [gms_names]; exact Hd.members.2.1
  have h : iuOf (gmsD d) mm.name = [httpURL mm.peer] := iuOf_mem (gmsD d) hnd (gmOf mm) (List.mem_map_of_mem hmm)
  rw [h]
  exact etcdstart.advOk_httpURL _ (addrOk_ipv4HostPort (Hd.peerAddrs.2 mm hmm).1)

end pure

/-! ## The start's peer address facts at a member's record -/

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [π : NetProtoGS]

/-- `bigSepL_mem` at an abstract `Φ` (no instance search on the predicate's unfolding). -/
theorem bigSepL_mem_any {A : Type _} (Φ : A → IProp GF) (l : List A) (x : A) (h : x ∈ l) :
    ([∗list] y ∈ l, Φ y) ⊢ Φ x :=
  BigSepL.bigSepL_mem h

/-- **A peer address fact of the start, at the member's network names**: every host `a` of the directory (at any
`pid`) serves the raft protocol of `memberNet gr (dirD d) γ`. -/
theorem peerFactAt (gr : GName) (γ : SrvRaft) (γk : KVNames) (d : Deployment) (pid : w64) (a : GoString)
    (h : go!"http://" ++ a ∈ dirD d pid) :
    peerAddrFactsAt (GF := GF) (G := hG.goose_globalGS) gr (dirD d) γ γk (cmsD d) ⊢
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh (memberNet gr (dirD d) γ γk))) := by
  obtain ⟨cm, hcm, -, hpe⟩ := cmsD_of_dirD d pid a h
  rw [← hpe]
  iintro H
  iunfold peerAddrFactsAt at H
  icases H with ⟨-, Hl⟩
  iapply peerAddrG_member gr (dirD d) γ γk cm.peer
  iapply (bigSepL_mem_any (fun m : ClusterMember => peerAddrG (Gg := hG.goose_globalGS) gr (dirD d) γ γk m.peer)
    (cmsD d) cm hcm) $$ Hl

/-- **The member's network's HTTP side from the start's peer facts** (`netHttpOk`, `NewServer`'s `#Hnet`): the
cluster's stream registry and every other member's host registered with the raft protocol (`netHttpOk_of_dir`), each
address dialed directly (`noProxyEnv`). -/
theorem netHttpOk_of_facts (gr : GName) (γ : SrvRaft) (γk : KVNames) (d : Deployment) (lid : w64) (hd0 : dirD d 0 = []) :
    peerAddrFactsAt (GF := GF) (G := hG.goose_globalGS) gr (dirD d) γ γk (cmsD d) ∗ noProxyEnv (hG := hG) ⊢
      netHttpOk (memberNet gr (dirD d) γ γk) lid := by
  iintro ⟨#Hpf, #Hnp⟩
  iapply netHttpOk_of_dir (memberNet gr (dirD d) γ γk) lid hd0
  isplitr
  · iunfold peerAddrFactsAt at Hpf
    icases Hpf with ⟨Hr, -⟩
    iunfold peerRegInv at Hr
    iExactEq Hr; rfl
  isplitl []
  rotate_left
  · iapply noProxyEnv_over $$ Hnp
  imodintro
  iintro %id %h %hh
  iunfold http.httpProtoAt
  isplitr
  · iapply (peerFactAt gr γ γk d id h hh.2) $$ Hpf
  iunfold http.proxyOk
  iright
  iapply noProxyEnv_http $$ Hnp

/-- **Every listed member's peer URL answers the raft protocol, from the start's peer facts** (`peerAddrsOk`, the
member's `rafthttp.memberNet`, M1 2026-12-06): `netHttpOk_of_facts`'s per-host step at every member, the member's own
included, each address dialed directly (`noProxyEnv`). -/
theorem peerAddrsOk_of_facts (gr : GName) (γ : SrvRaft) (γk : KVNames) (d : Deployment) :
    peerAddrFactsAt (GF := GF) (G := hG.goose_globalGS) gr (dirD d) γ γk (cmsD d) ∗ noProxyEnv (hG := hG) ⊢
      peerAddrsOk (memberNet gr (dirD d) γ γk) := by
  iintro ⟨#Hpf, #Hnp⟩
  iunfold peerAddrsOk
  imodintro
  iintro %id %h %hh
  iunfold http.httpProtoAt
  isplitr
  · iapply (peerFactAt gr γ γk d id h hh) $$ Hpf
  iunfold http.proxyOk
  iright
  iapply noProxyEnv_http $$ Hnp

/-- **`net.Listen("tcp", a)` at an address whose HTTP protocol is set** (`httpProtoAtG`): `net.Listen.specProto` at
the address's net protocols (net/http's for `P`, at the net library's registry the fact names). -/
theorem wp_Listen_httpProtoAtG (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (network a : GoString) (P : http.Proto GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ ⌜network = go!"tcp"⌝ ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) a P }}
      (App (App (Val (@! _root_.Perennial.net.Listen)) (Val #network)) (Val #a))
    {{ (l err : GoInterface), RET (PairV #l #err);
        (⌜err = GoInterface.nil⌝ ∗ netListenerOpen l a) ∨ ⌜err ≠ GoInterface.nil⌝ }} := by
  wp_start_folded as ⟨%Hn, Hp⟩
  iunfold http.httpProtoAtG at Hp
  icases Hp with ⟨-, %hx, %π', #Hap⟩
  wp_apply (@wp_ListenProto hx π' network a (http.httpCliP P) (http.httpSrvP P)) $$ [] as %l %err Hl
  · isplitr
    · ipureintro; exact Hn
    iexact Hap
  iapply HΦ
  iexact Hl

end facts

/-! ## The built member, split before `Start` -/

section split
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `serverConfig`'s configuration with auth off is its configuration at a member configuration whose `Auth`
field is the literal `false` (so that its fields reduce). -/
theorem memberCfg_off (c : server.Config) (lg cluster : Loc) (pu cu : GoSlice) (fg : GoInterface)
    (h : c.Auth' = false) :
    memberCfg c lg cluster pu cu fg = memberCfg { c with Auth' := false } lg cluster pu cu fg := by
  cases c
  simp only at h
  subst h
  rfl

/-- `serverConfig`'s configuration with auth on is its configuration at a member configuration whose `Auth`
field is the literal `true` (so that its fields reduce: the simple token provider, a TTL of 300 s). -/
theorem memberCfg_on (c : server.Config) (lg cluster : Loc) (pu cu : GoSlice) (fg : GoInterface)
    (h : c.Auth' = true) :
    memberCfg c lg cluster pu cu fg = memberCfg { c with Auth' := true } lg cluster pu cu fg := by
  cases c
  simp only at h
  subst h
  rfl

/-- **`serverConfig`'s token provider** (`NewServer_dist`'s auth premise): the simple provider, with a TTL (300 s)
positive and below `2 ^ 32` (with auth on or off since no-mode N3's milestone 2; its auth-on premise dropped in
m5a, where `NewServer_dist` takes it with auth off too). -/
theorem memberCfg_tokenOk (c : server.Config) (lg cluster : Loc) (pu cu : GoSlice) (fg : GoInterface) :
    (memberCfg c lg cluster pu cu fg).AuthToken' = go!"simple" ∧
      0 < uint.Z (memberCfg c lg cluster pu cu fg).TokenTTL' ∧
      uint.Z (memberCfg c lg cluster pu cu fg).TokenTTL' < 2 ^ 32 := by
  unfold memberCfg
  simp only
  refine ⟨?_, ?_, ?_⟩ <;> trivial

/-- **The WAL's slot of `serverConfig`'s configuration** (`wal.bootRes`): its data directory is the member's and
its dedicated WAL directory that directory's (`srvWalDirOf_lit`). -/
theorem memberCfg_bootRes (c : server.Config) (lg cluster : Loc) (pu cu : GoSlice) (fg : GoInterface) :
    memberAreasFresh (GF := GF) (memberDataDir c.Name') ⊢ wal.bootRes (memberCfg c lg cluster pu cu fg) :=
  wal.bootRes_intro _ _ (by unfold memberCfg; rfl)
    (by unfold memberCfg; exact srvWalDirOf_lit _)

theorem memberPeerServeRes_false (γn : NetNames GF) (τ : SrvTr GF) :
    memberPeerServeRes γn τ false ⊢
      [∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ := by
  unfold memberPeerServeRes
  simp only [Bool.false_eq_true, ↓reduceIte]
  try exact .rfl

theorem memberPeerServeRes_true (γn : NetNames GF) (τ : SrvTr GF) :
    ⊢ memberPeerServeRes γn τ true := by
  unfold memberPeerServeRes
  simp only [↓reduceIte]
  exact BI.true_intro

/-- **A built member, split before `Start`** (see the file header): the receiver's share of `s.readych`
(`srvReadyCh_recv`), and the member's place in the network with what `http.Serve`'s request goroutines borrow,
for the peer handler's server; `memberBuilt` is left with its peer address served. -/
theorem memberBuilt_split (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (lm : lease.Mode) :
    etcdstart.memberBuilt s ρ E₀ lg γn id N false (m := lm) ⊢
      etcdstart.memberBuilt s ρ E₀ lg γn id N true (m := lm) ∗ srvReadyRecv s ∗
      ∃ τ : SrvTr GF, srvNetMember γn s id τ ∗
        [∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ := by
  iintro H
  iunfold etcdstart.memberBuilt at H
  icases H with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hstk, Hwb, Hsb, Hserve, Hsv, Hoff, Hmr,
    Hrc, #Hnm, Htokp, Hps, Hlr, Hkeep, #Hcca⟩
  ihave Hps := memberPeerServeRes_false γn τ $$ Hps
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv s $$ Hrch with ⟨Hrch, #Hrr⟩
  isplitl [Hstk Hwb Hsb Hserve Hsv Hoff Hmr Hrch Hrc Htokp Hlr Hkeep]
  · iunfold etcdstart.memberBuilt
    iexists γA, ci, TM, E, γrn, b, cfg, γk, τ, γa
    isplitr
    · ipureintro; exact HE
    isplitl [Hstk]
    · iexact Hstk
    isplitl [Hwb]
    · iexact Hwb
    isplitl [Hsb]
    · iexact Hsb
    isplitl [Hserve]
    · iexact Hserve
    isplitl [Hsv]
    · iexact Hsv
    isplitl [Hoff]
    · iexact Hoff
    isplitl [Hmr]
    · iexact Hmr
    isplitl [Hrch Hrc]
    · iunfold srvReadyCloser
      isplitl [Hrch]
      · iexact Hrch
      iexact Hrc
    isplitr
    · iexact Hnm
    isplitl [Htokp]
    · iexact Htokp
    isplitr
    · iapply memberPeerServeRes_true γn τ
    isplitl [Hlr]
    · iexact Hlr
    isplitl [Hkeep]
    · iexact Hkeep
    iexact Hcca
  · isplitr
    · iexact Hrr
    iexists τ
    isplitr
    · iexact Hnm
    iexact Hps

/-- **A started member's request view** (persistent), split off `memberUp`: what etcd's peer handler takes
(`NewPeerHandler_dist`, `PeerServe_dist`, at auth off). -/
theorem memberUp_req (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) :
    etcdstart.memberUp s ρ E₀ lg γn id lm ⊢
      etcdstart.memberUp s ρ E₀ lg γn id lm ∗ ∃ (E : apply.AEnv GF) (ρ' : ReqNames),
        isServerReqM false s E ρ' := by
  iintro H
  iunfold etcdstart.memberUp at H
  icases H with ⟨%E, %cfg, %γw, %HE, Hstk, Hrs, #Hreq, Hrest⟩
  isplitl [Hstk Hrs Hrest]
  · iunfold etcdstart.memberUp
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    isplitl [Hstk]
    · iexact Hstk
    isplitl [Hrs]
    · iexact Hrs
    isplitr
    · iexact Hreq
    iexact Hrest
  · iexists E, { ρ with wait := γw }
    iExactEq Hreq; rw [HE.2.1]

/-- **`memberBuilt_split` with the lessor at `γl`** (F7 step 3's preparation): the same split of
`etcdstart.memberBuiltL`, which keeps its lessor name. -/
theorem memberBuiltL_split (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (lm : lease.Mode) (γl : GName) :
    etcdstart.memberBuiltL s ρ E₀ lg γn id N false lm γl ⊢
      etcdstart.memberBuiltL s ρ E₀ lg γn id N true lm γl ∗ srvReadyRecv s ∗
      ∃ τ : SrvTr GF, srvNetMember γn s id τ ∗
        [∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ := by
  iintro H
  iunfold etcdstart.memberBuiltL at H
  icases H with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hstk, Hwb, Hsb, Hserve, Hsv, Hoff, Hmr,
    Hrc, #Hnm, Htokp, Hps, Hlr, Hkeep, #Hcca⟩
  ihave Hps := memberPeerServeRes_false γn τ $$ Hps
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv s $$ Hrch with ⟨Hrch, #Hrr⟩
  isplitl [Hstk Hwb Hsb Hserve Hsv Hoff Hmr Hrch Hrc Htokp Hlr Hkeep]
  · iunfold etcdstart.memberBuiltL
    iexists γA, ci, TM, E, γrn, b, cfg, γk, τ, γa
    isplitr
    · ipureintro; exact HE
    isplitl [Hstk]
    · iexact Hstk
    isplitl [Hwb]
    · iexact Hwb
    isplitl [Hsb]
    · iexact Hsb
    isplitl [Hserve]
    · iexact Hserve
    isplitl [Hsv]
    · iexact Hsv
    isplitl [Hoff]
    · iexact Hoff
    isplitl [Hmr]
    · iexact Hmr
    isplitl [Hrch Hrc]
    · iunfold srvReadyCloser
      isplitl [Hrch]
      · iexact Hrch
      iexact Hrc
    isplitr
    · iexact Hnm
    isplitl [Htokp]
    · iexact Htokp
    isplitr
    · iapply memberPeerServeRes_true γn τ
    isplitl [Hlr]
    · iexact Hlr
    isplitl [Hkeep]
    · iexact Hkeep
    iexact Hcca
  · isplitr
    · iexact Hrr
    iexists τ
    isplitr
    · iexact Hnm
    iexact Hps

/-- **`memberUp_req` with the lessor at `γl`** (F7 step 3's preparation): the request view split off
`etcdstart.memberUpL`, which keeps its lessor name; at a mode (auth off's), as `NewPeerHandler_dist` takes it, with
(#85 S2) the peer routes' footprint `srvPeerServeOk` at the same names and the reader slot of `s.lgMu` lent. -/
theorem memberUpL_req (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) :
    etcdstart.memberUpL s ρ E₀ lg γn id lm γl ⊢
      (srvLgReader s -∗ etcdstart.memberUpL s ρ E₀ lg γn id lm γl) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  ihave H := etcdstart.memberUpL_K s ρ E₀ lg γn id lm γl $$ H
  icases etcdstart.memberUpLK_req false s ρ E₀ lg γn id lm γl $$ H with ⟨Hk, Hlg, Hreq⟩
  iframe Hlg Hreq
  iintro Hlg
  iapply etcdstart.memberUpLK_false s ρ E₀ lg γn id lm γl
  iapply Hk $$ Hlg

/-- **`memberBuiltL_split` with auth on** (#50 F7 S2 step 4): the same split of `etcdstart.memberBuiltOnL`. -/
theorem memberBuiltOnL_split (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (γa : auth.AuthNames) (lm : lease.Mode) (γl : GName) :
    etcdstart.memberBuiltOnL s ρ E₀ lg γn id N false γa lm γl ⊢
      etcdstart.memberBuiltOnL s ρ E₀ lg γn id N true γa lm γl ∗ srvReadyRecv s ∗
      ∃ τ : SrvTr GF, srvNetMember γn s id τ ∗
        [∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ := by
  iintro H
  iunfold etcdstart.memberBuiltOnL at H
  icases H with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %HE, Hwb, Hsb, Hserve, Hsv, Hoff, Hmr,
    Hrc, #Hnm, Htokp, Hps, Hlr, Hkeep, #Htls, #HBF, #Hreg⟩
  ihave Hps := memberPeerServeRes_false γn τ $$ Hps
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv s $$ Hrch with ⟨Hrch, #Hrr⟩
  isplitl [Hwb Hsb Hserve Hsv Hoff Hmr Hrch Hrc Htokp Hlr Hkeep]
  · iunfold etcdstart.memberBuiltOnL
    iexists γA, ci, TM, E, γrn, b, cfg, γk, τ
    isplitr
    · ipureintro; exact HE
    isplitl [Hwb]
    · iexact Hwb
    isplitl [Hsb]
    · iexact Hsb
    isplitl [Hserve]
    · iexact Hserve
    isplitl [Hsv]
    · iexact Hsv
    isplitl [Hoff]
    · iexact Hoff
    isplitl [Hmr]
    · iexact Hmr
    isplitl [Hrch Hrc]
    · iunfold srvReadyCloser
      isplitl [Hrch]
      · iexact Hrch
      iexact Hrc
    isplitr
    · iexact Hnm
    isplitl [Htokp]
    · iexact Htokp
    isplitr
    · iapply memberPeerServeRes_true γn τ
    isplitl [Hlr]
    · iexact Hlr
    isplitl [Hkeep]
    · iexact Hkeep
    isplitr
    · iexact Htls
    isplitr
    · iexact HBF
    iexact Hreg
  · isplitr
    · iexact Hrr
    iexists τ
    isplitr
    · iexact Hnm
    iexact Hps

/-- **`memberUpL_req` with auth on** (#50 F7 S2 step 4): the request view (at the auth slot `AuthC.on γa`'s
mode), split off `etcdstart.memberUpOnL`, with (#85 S2) the peer routes' footprint `srvPeerServeOk` at the same names
and the reader slot of `s.lgMu` lent. -/
theorem memberUpOnL_req (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (lm : lease.Mode) (γl : GName) :
    etcdstart.memberUpOnL s ρ E₀ lg γn id γa lm γl ⊢
      (srvLgReader s -∗ etcdstart.memberUpOnL s ρ E₀ lg γn id γa lm γl) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold etcdstart.memberUpOnL at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, Htls,
    Hbon, #Hreg, #Hlrd⟩
  ihave #Hl := srvLeaseRd_lessorRd s E lm $$ Hlrd
  icases Hl with ⟨#Hl1, #Hl2⟩
  isplitl [Hlb Hgo Hrr Hwb Hsf Hbemu Hpc Htls Hbon]
  · iintro Hlg
    iunfold etcdstart.memberUpOnL
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Htls Hbon Hreg Hlrd
  isplitl [Hlg]
  · iexact Hlg
  iexists (AuthC.on γa).isOn, E, { ρ with wait := γw }
  isplitr
  · iexact Hreq
  iapply srvPeerServeOk_intro (AuthC.on γa).isOn s E { ρ with wait := γw }
  isplitr
  · iexact Hreq
  isplitr
  · iexact Hrd
  isplitr
  · iexact Hl1
  isplitr
  · iexact Hl2
  isplitr
  · iexact Hpool
  isplitr
  · iexact Hvp
  iexact Hcvo

/-- `memberUpOnL_req` with the request names' read names those of the row (#99 boot8). -/
theorem memberUpOnL_reqRd (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (lm : lease.Mode) (γl : GName) :
    etcdstart.memberUpOnL s ρ E₀ lg γn id γa lm γl ⊢
      (srvLgReader s -∗ etcdstart.memberUpOnL s ρ E₀ lg γn id γa lm γl) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold etcdstart.memberUpOnL at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, Htls,
    Hbon, #Hreg, #Hlrd⟩
  ihave #Hl := srvLeaseRd_lessorRd s E lm $$ Hlrd
  icases Hl with ⟨#Hl1, #Hl2⟩
  isplitl [Hlb Hgo Hrr Hwb Hsf Hbemu Hpc Htls Hbon]
  · iintro Hlg
    iunfold etcdstart.memberUpOnL
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Htls Hbon Hreg Hlrd
  isplitl [Hlg]
  · iexact Hlg
  iexists (AuthC.on γa).isOn, E, { ρ with wait := γw }
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hreq
  iapply srvPeerServeOk_intro (AuthC.on γa).isOn s E { ρ with wait := γw }
  isplitr
  · iexact Hreq
  isplitr
  · iexact Hrd
  isplitr
  · iexact Hl1
  isplitr
  · iexact Hl2
  isplitr
  · iexact Hpool
  isplitr
  · iexact Hvp
  iexact Hcvo

end split

end etcd_dist
end EtcdGrove
end Perennial

end
