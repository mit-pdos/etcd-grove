/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__AddFlags.lean`: one step for each flag, over the registrations of
`Proof/flag/Bound.lean`. Lean-first (real start-up, 2026-12-24). The steps follow `config.go`'s `AddFlags` line by line.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__AddFlags
public import Proof.go_etcd_io.etcd.pkg.v3.flags.ValueLaws
public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewUniqueURLsWithExceptions
public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewUniqueStringsValue
public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewStringsValue
public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewUint32Value
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__AddFlag
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Assumptions]

private theorem idAcc (P : IProp GF) : P ⊢ P ∗ (P -∗ P) := by
  iintro H; iframe H; iintro H; iexact H

/-- What `NewUniqueURLsWithExceptions` makes of the defaults `AddFlags` gives it. -/
private def newSt (s e : GoString) : flags.URLsSt :=
  if s = [] then { allowed := [e] } else if s = e then { texts := [s], allowed := [e] }
  else { texts := [s], urls := [netutil.peerURLOf s], allowed := [e] }

private theorem newSt_len (s e : GoString) (h : s.length < 2 ^ 61) :
    (newSt s e).texts.length ≤ 2 ^ 62 ∧ (flags.joinComma (newSt s e).texts).length < 2 ^ 61 := by
  unfold newSt
  split
  · exact ⟨by simp, by simp [flags.joinComma]⟩
  split
  · exact ⟨by simp, by simpa [flags.joinComma] using h⟩
  · exact ⟨by simp, by simpa [flags.joinComma] using h⟩

private theorem newURLs (h : flags.NewUniqueURLsWithExceptions.spec (GF := GF) (hG := hG)) (s e : GoString)
    (hs : s = [] ∨ s = e ∨ types.plainPeerURL s) (sl : GoSlice) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ sl ↦*{dq} [e] }}
      (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewUniqueURLsWithExceptions)) (Val #s)) (Val #sl))
    {{ (p : Loc), RET #p; flags.ownUniqueURLs p (newSt s e) }} := by
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  iapply h s sl dq [e] (by rcases hs with h | h | h <;> simp [h]) $$ [Hsl]
  · iframe Hsl; iexact Hpkg
  inext
  iintro %p %st ⟨%hst, H⟩
  have : st = newSt s e := by
    unfold newSt
    by_cases h0 : s = []
    · rw [if_pos h0] at hst ⊢; exact hst
    rw [if_neg h0] at hst ⊢
    unfold flags.urlsSet at hst
    rw [if_neg (by simp)] at hst
    by_cases h1 : s = e
    · rw [if_pos h1]
      rw [if_pos (by simp [h1])] at hst
      obtain ⟨l, hl, rfl⟩ := hst
      rw [flags.sortedSet_singleton hl]
    · rw [if_neg h1]
      rw [if_neg (by simpa using h1)] at hst
      obtain ⟨u, hu, rfl⟩ := hst
      have hp := (hs.resolve_left h0).resolve_left h1
      rw [netutil.parsedPeerURL_unique s _ _ hu (netutil.peerURLOf_parsed s hp)]
  subst this
  iapply HΦ $$ H

private theorem newStrs (h : flags.NewUniqueStringsValue.spec (GF := GF) (hG := hG)) (s : GoString) (l : List GoString)
    (hs : s = [] ∧ l = [] ∨ s ≠ [] ∧ l = [s] ∧ ∀ c ∈ s, c ≠ W8 44) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags }}
      (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewUniqueStringsValue)) (Val #s))
    {{ (p : Loc), RET #p; flags.ownUniqueStrings p l }} := by
  iintro %Φ #Hpkg HΦ
  iapply h s $$ Hpkg
  inext
  iintro %p %l' ⟨%hl, H⟩
  have hs : (if s = [] then [] else _root_.Perennial.strings.split s go!",") = l ∧ l.length ≤ 1 := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨h0, rfl, hc⟩
    · exact ⟨rfl, by simp⟩
    · refine ⟨?_, by simp⟩
      rw [if_neg h0]
      refine _root_.Perennial.strings.split_not_found _ _ fun j hj => ?_
      exact hc (W8 44) (List.mem_of_mem_drop (hj.subset (by simp))) rfl
  rw [hs.1] at hl
  have : l' = l := flags.sortedSet_unique hl (flags.sortedSet_self (by
    match l, hs.2 with
    | [], _ => exact .nil
    | [x], _ => exact List.pairwise_singleton _ _))
  subst this
  iapply HΦ $$ H

/-- The names of the server gate's features. -/
private def gateKeys : List GoString := serverFeatures ++ [go!"AllAlpha", go!"AllBeta"]

private theorem gateKeys_mem (k : GoString) : k ∈ gateKeys ↔ (serverGateKnown !! k).isSome := by
  constructor
  · intro h
    simp only [gateKeys, serverFeatures, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
      simp (config := { decide := true }) [serverFeatureSpecs, featuregate.defaultKnown, GMap.lookup_insert_eq_iff, GMap.lookup_union]
  · intro h
    by_cases hk : k ∈ gateKeys
    · exact hk
    exfalso
    simp only [gateKeys, serverFeatures, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hk
    simp [serverFeatureSpecs, featuregate.defaultKnown, GMap.lookup_insert_eq_iff, GMap.lookup_union, Ne.symm h1,
      Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10,
      Ne.symm h11, Ne.symm h12] at h

set_option maxRecDepth 20000 in
private theorem knownLines_len : (go!"\n".intercalate (featuregate.knownLines serverGateKnown)).length < 2 ^ 61 := by
  unfold featuregate.knownLines
  rw [featuregate.length_intercalate_perm _ (featuregate.toList_perm_keys serverGateKnown gateKeys featuregate.knownLine
    gateKeys_mem (by decide +kernel))]
  simp (config := { decide := true }) [gateKeys, serverFeatures, serverFeatureSpecs, featuregate.defaultKnown,
    GMap.lookup_insert_eq_iff, GMap.lookup_union, featuregate.knownLine, featuregate.spec, featuregate.boolStr,
    featuregate.length_intercalate_cons]

private theorem gateLines_len : (go!",".intercalate (featuregate.gateLines ∅)).length < 2 ^ 61 := by
  have h : (∅ : GMap GoString Bool).toList = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    rintro ⟨k, v⟩ hk
    rw [GMap.mem_toList] at hk
    simp at hk
  unfold featuregate.gateLines
  rw [h]
  simp

-- the program is a nest of 107 statements
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem embed.Config.AddFlags.wp_proof
    (wp_StringVar : flag.FlagSet.StringVar.spec (GF := GF) (hG := hG))
    (wp_BoolVar : flag.FlagSet.BoolVar.spec (GF := GF) (hG := hG))
    (wp_IntVar : flag.FlagSet.IntVar.spec (GF := GF) (hG := hG))
    (wp_Int64Var : flag.FlagSet.Int64Var.spec (GF := GF) (hG := hG))
    (wp_UintVar : flag.FlagSet.UintVar.spec (GF := GF) (hG := hG))
    (wp_Uint64Var : flag.FlagSet.Uint64Var.spec (GF := GF) (hG := hG))
    (wp_DurationVar : flag.FlagSet.DurationVar.spec (GF := GF) (hG := hG))
    (wp_Var : flag.FlagSet.Var.spec (GF := GF) (hG := hG))
    (wp_NewURLs : flags.NewUniqueURLsWithExceptions.spec (GF := GF) (hG := hG))
    (wp_NewUniqueStrings : flags.NewUniqueStringsValue.spec (GF := GF) (hG := hG))
    (wp_NewStrings : flags.NewStringsValue.spec (GF := GF) (hG := hG))
    (wp_NewUint32 : flags.NewUint32Value.spec (GF := GF) (hG := hG))
    (wp_URLsString : flags.UniqueURLs.String.spec (GF := GF) (hG := hG))
    (wp_UStringsString : flags.UniqueStringsValue.String.spec (GF := GF) (hG := hG))
    (wp_StringsString : flags.StringsValue.String.spec (GF := GF) (hG := hG))
    (wp_uint32String : flags.uint32Value.String.spec (GF := GF) (hG := hG))
    (wp_AddFlag : featuregate.featureGate.AddFlag.spec (GF := GF) (hG := hG)) :
    embed.Config.AddFlags.spec (GF := GF) (hG := hG) := by
  intro p fs r lvl g σ0
  wp_start as ⟨#Hv, #Hlvl, #Hfmt, HF, Hc, Hdisc, #HRT, Hown, Hgate⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.flag $$ []
  · iframe #
  ihave #Hflags : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags $$ []
  · iframe #
  ihave ⟨#Hda, #Hdc⟩ := embed.varsInit_urls $$ Hv
  unfold embed.ownDiscovery embed.raftTimeouts
  icases Hdisc with ⟨Hsec, Hauth⟩
  icases HRT with ⟨#HC1, #HC2⟩
  let B (l : embed.FlagLocs) := embed.flagBindings p r.secure r.auth r.gate l
  have hB : ∀ l, flag.bindingsOk ((B l).map Prod.fst) := fun l => by
    rw [embed.flagBindings_names]; exact embed.flagNames_ok
  obtain ⟨c, hc⟩ : ∃ c, c = embed.defaultCfg r lvl := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨sc, hsc⟩ : ∃ sc, sc = { (zeroValDef : _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig) with InsecureTransport' := true } := ⟨_, rfl⟩
  obtain ⟨au, hau⟩ : ∃ au, au = (zeroValDef : _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig) := ⟨_, rfl⟩
  rw [← hsc, ← hau]
  have hsec : c.DiscoveryCfg'.ConfigSpec'.Secure' = r.secure := by subst hc; rfl
  have hauth : c.DiscoveryCfg'.ConfigSpec'.Auth' = r.auth := by subst hc; rfl
  obtain ⟨l0, hl0⟩ : ∃ l', l' = ({} : embed.FlagLocs) := ⟨_, rfl⟩
  rw [show ([] : flag.Bindings) = (B l0).take 0 from rfl]
  wp_auto
  -- data-dir
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l0) (hB _) fs 0 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Dir" p) go!"data-dir" _ c.Dir' c.Dir' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- wal-dir
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l0) (hB _) fs 1 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WalDir" p) go!"wal-dir" _ c.WalDir' c.WalDir' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- listen-peer-urls
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl0 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs go!"http://localhost:2380" go!"" (by decide) _ _ $$ [Hsl] as %qlistenPeer HVlistenPeer
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qlistenPeer
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qlistenPeer (newSt go!"http://localhost:2380" go!"") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l1, hl1⟩ : ∃ l', l' = { l0 with listenPeer := qlistenPeer } := ⟨_, rfl⟩
  rw [show (B l0).take 2 = (B l1).take 2 by rw [hl1]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l1) (hB _) fs 2 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qlistenPeer) go!"listen-peer-urls" _ _ _ (by rw [hl1]; rfl) $$ [HF HVlistenPeer] as ⟨HF, HVlistenPeer⟩
  · iframe HF HVlistenPeer; iframe #
  iclear Hok Hstr
  try wp_auto
  -- listen-client-urls
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs go!"http://localhost:2379" go!"" (by decide) _ _ $$ [Hsl] as %qlistenClient HVlistenClient
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qlistenClient
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qlistenClient (newSt go!"http://localhost:2379" go!"") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l2, hl2⟩ : ∃ l', l' = { l1 with listenClient := qlistenClient } := ⟨_, rfl⟩
  rw [show (B l1).take 3 = (B l2).take 3 by rw [hl2]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l2) (hB _) fs 3 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qlistenClient) go!"listen-client-urls" _ _ _ (by rw [hl2]; rfl) $$ [HF HVlistenClient] as ⟨HF, HVlistenClient⟩
  · iframe HF HVlistenClient; iframe #
  iclear Hok Hstr
  try wp_auto
  -- listen-client-http-urls
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs (go!"" : GoString) go!"" (by decide) _ _ $$ [Hsl] as %qlistenClientHttp HVlistenClientHttp
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qlistenClientHttp
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qlistenClientHttp (newSt (go!"" : GoString) go!"") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l3, hl3⟩ : ∃ l', l' = { l2 with listenClientHttp := qlistenClientHttp } := ⟨_, rfl⟩
  rw [show (B l2).take 4 = (B l3).take 4 by rw [hl3]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l3) (hB _) fs 4 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qlistenClientHttp) go!"listen-client-http-urls" _ _ _ (by rw [hl3]; rfl) $$ [HF HVlistenClientHttp] as ⟨HF, HVlistenClientHttp⟩
  · iframe HF HVlistenClientHttp; iframe #
  iclear Hok Hstr
  try wp_auto
  -- listen-metrics-urls
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl3 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs (go!"" : GoString) go!"" (by decide) _ _ $$ [Hsl] as %qlistenMetrics HVlistenMetrics
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qlistenMetrics
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qlistenMetrics (newSt (go!"" : GoString) go!"") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l4, hl4⟩ : ∃ l', l' = { l3 with listenMetrics := qlistenMetrics } := ⟨_, rfl⟩
  rw [show (B l3).take 5 = (B l4).take 5 by rw [hl4]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l4) (hB _) fs 5 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qlistenMetrics) go!"listen-metrics-urls" _ _ _ (by rw [hl4]; rfl) $$ [HF HVlistenMetrics] as ⟨HF, HVlistenMetrics⟩
  · iframe HF HVlistenMetrics; iframe #
  iclear Hok Hstr
  try wp_auto
  -- max-wals
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l4) (hB _) fs 6 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxWalFiles" p) go!"max-wals" _ c.MaxWalFiles' c.MaxWalFiles' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- name
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l4) (hB _) fs 7 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Name" p) go!"name" _ c.Name' c.Name' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- snapshot-count
  wp_apply flag.wp_Uint64Var_bound wp_Uint64Var (B l4) (hB _) fs 8 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCount" p) go!"snapshot-count" _ c.SnapshotCount' c.SnapshotCount' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- heartbeat-interval
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l4) (hB _) fs 9 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"TickMs" p) go!"heartbeat-interval" _ c.TickMs' c.TickMs' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- election-timeout
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l4) (hB _) fs 10 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ElectionMs" p) go!"election-timeout" _ c.ElectionMs' c.ElectionMs' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- initial-election-tick-advance
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l4) (hB _) fs 11 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialElectionTickAdvance" p) go!"initial-election-tick-advance" _ c.InitialElectionTickAdvance' c.InitialElectionTickAdvance' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- quota-backend-bytes
  wp_apply flag.wp_Int64Var_bound wp_Int64Var (B l4) (hB _) fs 12 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"QuotaBackendBytes" p) go!"quota-backend-bytes" _ c.QuotaBackendBytes' c.QuotaBackendBytes' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- backend-bbolt-freelist-type
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l4) (hB _) fs 13 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BackendFreelistType" p) go!"backend-bbolt-freelist-type" _ c.BackendFreelistType' c.BackendFreelistType' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- backend-batch-interval
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l4) (hB _) fs 14 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BackendBatchInterval" p) go!"backend-batch-interval" _ c.BackendBatchInterval' c.BackendBatchInterval' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- backend-batch-limit
  wp_apply flag.wp_IntVar_bound wp_IntVar (B l4) (hB _) fs 15 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BackendBatchLimit" p) go!"backend-batch-limit" _ c.BackendBatchLimit' c.BackendBatchLimit' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- max-txn-ops
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l4) (hB _) fs 16 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxTxnOps" p) go!"max-txn-ops" _ c.MaxTxnOps' c.MaxTxnOps' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- max-request-bytes
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l4) (hB _) fs 17 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxRequestBytes" p) go!"max-request-bytes" _ c.MaxRequestBytes' c.MaxRequestBytes' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- grpc-keepalive-min-time
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l4) (hB _) fs 18 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"GRPCKeepAliveMinTime" p) go!"grpc-keepalive-min-time" _ c.GRPCKeepAliveMinTime' c.GRPCKeepAliveMinTime' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- grpc-keepalive-interval
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l4) (hB _) fs 19 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"GRPCKeepAliveInterval" p) go!"grpc-keepalive-interval" _ c.GRPCKeepAliveInterval' c.GRPCKeepAliveInterval' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- grpc-keepalive-timeout
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l4) (hB _) fs 20 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"GRPCKeepAliveTimeout" p) go!"grpc-keepalive-timeout" _ c.GRPCKeepAliveTimeout' c.GRPCKeepAliveTimeout' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- socket-reuse-port
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l4) (hB _) fs 21 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts go!"ReusePort" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SocketOpts" p)) go!"socket-reuse-port" _ c.SocketOpts'.ReusePort' c.SocketOpts'.ReusePort' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- socket-reuse-address
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l4) (hB _) fs 22 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts go!"ReuseAddress" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SocketOpts" p)) go!"socket-reuse-address" _ c.SocketOpts'.ReuseAddress' c.SocketOpts'.ReuseAddress' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- max-concurrent-streams
  wp_apply wp_NewUint32 c.MaxConcurrentStreams' as %qmaxStreams HVmaxStreams
  ihave #Hok := flags.uint32Value_ok qmaxStreams
  ihave #Hstr := flags.uint32Value_string wp_uint32String qmaxStreams c.MaxConcurrentStreams' $$ Hflags
  obtain ⟨l5, hl5⟩ : ∃ l', l' = { l4 with maxStreams := qmaxStreams } := ⟨_, rfl⟩
  rw [show (B l4).take 23 = (B l5).take 23 by rw [hl5]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l5) (hB _) fs 23 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty qmaxStreams) go!"max-concurrent-streams" _ _ _ (by rw [hl5]; rfl) $$ [HF HVmaxStreams] as ⟨HF, HVmaxStreams⟩
  · iframe HF HVmaxStreams; iframe #
  iclear Hok Hstr
  try wp_auto
  -- raft-read-timeout
  iapply fupd_wp
  imod (startCell_borrow ⊤ CoPset.subseteq_top _ _ (ownInitLb g σ0) (ownInitLb_state g σ0)) $$ HC1 Hown with ⟨HR1, Hback⟩
  imodintro
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l5) (hB _) fs 24 [] (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnReadTimeout) go!"raft-read-timeout" _ (W64 5000000000) (W64 5000000000) (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnReadTimeout ↦ (W64 5000000000) : IProp GF) rfl rfl (idAcc _) $$ [HF HR1] as ⟨HF, HR1⟩
  · iframe HF HR1
  iapply fupd_wp
  imod Hback $$ HR1 with Hown
  imodintro
  -- raft-write-timeout
  iapply fupd_wp
  imod (startCell_borrow ⊤ CoPset.subseteq_top _ _ (ownInitLb g σ0) (ownInitLb_state g σ0)) $$ HC2 Hown with ⟨HR2, Hback⟩
  imodintro
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l5) (hB _) fs 25 [] (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnWriteTimeout) go!"raft-write-timeout" _ (W64 5000000000) (W64 5000000000) (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnWriteTimeout ↦ (W64 5000000000) : IProp GF) rfl rfl (idAcc _) $$ [HF HR2] as ⟨HF, HR2⟩
  · iframe HF HR2
  iapply fupd_wp
  imod Hback $$ HR2 with Hown
  imodintro
  -- initial-advertise-peer-urls
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl5 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs go!"http://localhost:2380" go!"" (by decide) _ _ $$ [Hsl] as %qadvertisePeer HVadvertisePeer
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qadvertisePeer
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qadvertisePeer (newSt go!"http://localhost:2380" go!"") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l6, hl6⟩ : ∃ l', l' = { l5 with advertisePeer := qadvertisePeer } := ⟨_, rfl⟩
  rw [show (B l5).take 26 = (B l6).take 26 by rw [hl6]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l6) (hB _) fs 26 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qadvertisePeer) go!"initial-advertise-peer-urls" _ _ _ (by rw [hl6]; rfl) $$ [HF HVadvertisePeer] as ⟨HF, HVadvertisePeer⟩
  · iframe HF HVadvertisePeer; iframe #
  iclear Hok Hstr
  try wp_auto
  -- advertise-client-urls
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl6 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs go!"http://localhost:2379" go!"" (by decide) _ _ $$ [Hsl] as %qadvertiseClient HVadvertiseClient
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qadvertiseClient
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qadvertiseClient (newSt go!"http://localhost:2379" go!"") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l7, hl7⟩ : ∃ l', l' = { l6 with advertiseClient := qadvertiseClient } := ⟨_, rfl⟩
  rw [show (B l6).take 27 = (B l7).take 27 by rw [hl7]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l7) (hB _) fs 27 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qadvertiseClient) go!"advertise-client-urls" _ _ _ (by rw [hl7]; rfl) $$ [HF HVadvertiseClient] as ⟨HF, HVadvertiseClient⟩
  · iframe HF HVadvertiseClient; iframe #
  iclear Hok Hstr
  try wp_auto
  -- discovery-endpoints
  wp_apply newStrs wp_NewUniqueStrings (go!"" : GoString) [] (by decide) as %qendpoints HVendpoints
  ihave #Hok := flags.UniqueStringsValue_ok qendpoints
  ihave #Hstr := flags.UniqueStringsValue_string wp_UStringsString qendpoints [] (by decide) (by decide) $$ Hflags
  obtain ⟨l8, hl8⟩ : ∃ l', l' = { l7 with endpoints := qendpoints } := ⟨_, rfl⟩
  rw [show (B l7).take 28 = (B l8).take 28 by rw [hl8]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l8) (hB _) fs 28 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty qendpoints) go!"discovery-endpoints" _ _ _ (by rw [hl8]; rfl) $$ [HF HVendpoints] as ⟨HF, HVendpoints⟩
  · iframe HF HVendpoints; iframe #
  iclear Hok Hstr
  try wp_auto
  -- discovery-token
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 29 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"Token" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p)) go!"discovery-token" _ (go!"" : GoString) c.DiscoveryCfg'.Token' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- discovery-dial-timeout
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l8) (hB _) fs 30 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"DialTimeout" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p))) go!"discovery-dial-timeout" _ c.DiscoveryCfg'.ConfigSpec'.DialTimeout' c.DiscoveryCfg'.ConfigSpec'.DialTimeout' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- discovery-request-timeout
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l8) (hB _) fs 31 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"RequestTimeout" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p))) go!"discovery-request-timeout" _ c.DiscoveryCfg'.ConfigSpec'.RequestTimeout' c.DiscoveryCfg'.ConfigSpec'.RequestTimeout' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- discovery-keepalive-time
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l8) (hB _) fs 32 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"KeepAliveTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p))) go!"discovery-keepalive-time" _ c.DiscoveryCfg'.ConfigSpec'.KeepAliveTime' c.DiscoveryCfg'.ConfigSpec'.KeepAliveTime' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- discovery-keepalive-timeout
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l8) (hB _) fs 33 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"KeepAliveTimeout" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p))) go!"discovery-keepalive-timeout" _ c.DiscoveryCfg'.ConfigSpec'.KeepAliveTimeout' c.DiscoveryCfg'.ConfigSpec'.KeepAliveTimeout' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- discovery-insecure-transport
  rw [hsec]
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l8) (hB _) fs 34 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"InsecureTransport" r.secure) go!"discovery-insecure-transport" _ true sc.InsecureTransport' (r.secure ↦ sc : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hsec] as ⟨HF, Hsec⟩
  · iframe HF Hsec
  -- discovery-insecure-skip-tls-verify
  rw [hsec]
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l8) (hB _) fs 35 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"InsecureSkipVerify" r.secure) go!"discovery-insecure-skip-tls-verify" _ false sc.InsecureSkipVerify' (r.secure ↦ sc : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hsec] as ⟨HF, Hsec⟩
  · iframe HF Hsec
  -- discovery-cert
  rw [hsec]
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 36 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"Cert" r.secure) go!"discovery-cert" _ (go!"" : GoString) sc.Cert' (r.secure ↦ sc : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hsec] as ⟨HF, Hsec⟩
  · iframe HF Hsec
  -- discovery-key
  rw [hsec]
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 37 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"Key" r.secure) go!"discovery-key" _ (go!"" : GoString) sc.Key' (r.secure ↦ sc : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hsec] as ⟨HF, Hsec⟩
  · iframe HF Hsec
  -- discovery-cacert
  rw [hsec]
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 38 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"Cacert" r.secure) go!"discovery-cacert" _ (go!"" : GoString) sc.Cacert' (r.secure ↦ sc : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hsec] as ⟨HF, Hsec⟩
  · iframe HF Hsec
  -- discovery-user
  rw [hauth]
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 39 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig go!"Username" r.auth) go!"discovery-user" _ (go!"" : GoString) au.Username' (r.auth ↦ au : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hauth] as ⟨HF, Hauth⟩
  · iframe HF Hauth
  -- discovery-password
  rw [hauth]
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 40 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig go!"Password" r.auth) go!"discovery-password" _ (go!"" : GoString) au.Password' (r.auth ↦ au : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hauth] as ⟨HF, Hauth⟩
  · iframe HF Hauth
  -- discovery-srv
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 41 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DNSCluster" p) go!"discovery-srv" _ c.DNSCluster' c.DNSCluster' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- discovery-srv-name
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 42 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DNSClusterServiceName" p) go!"discovery-srv-name" _ c.DNSClusterServiceName' c.DNSClusterServiceName' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- initial-cluster
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 43 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialCluster" p) go!"initial-cluster" _ c.InitialCluster' c.InitialCluster' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- initial-cluster-token
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 44 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialClusterToken" p) go!"initial-cluster-token" _ c.InitialClusterToken' c.InitialClusterToken' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- strict-reconfig-check
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l8) (hB _) fs 45 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"StrictReconfigCheck" p) go!"strict-reconfig-check" _ c.StrictReconfigCheck' c.StrictReconfigCheck' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- pre-vote
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l8) (hB _) fs 46 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PreVote" p) go!"pre-vote" _ c.PreVote' c.PreVote' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- cert-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 47 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"cert-file" _ (go!"" : GoString) c.ClientTLSInfo'.CertFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- key-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 48 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"KeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"key-file" _ (go!"" : GoString) c.ClientTLSInfo'.KeyFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- client-cert-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 49 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"client-cert-file" _ (go!"" : GoString) c.ClientTLSInfo'.ClientCertFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- client-key-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 50 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientKeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"client-key-file" _ (go!"" : GoString) c.ClientTLSInfo'.ClientKeyFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- client-cert-auth
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l8) (hB _) fs 51 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertAuth" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"client-cert-auth" _ false c.ClientTLSInfo'.ClientCertAuth' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- client-crl-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l8) (hB _) fs 52 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CRLFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"client-crl-file" _ (go!"" : GoString) c.ClientTLSInfo'.CRLFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- client-cert-allowed-hostname
  wp_apply wp_NewStrings as %qclientHostnames HVclientHostnames
  ihave #Hok := flags.StringsValue_ok qclientHostnames
  ihave #Hstr := flags.StringsValue_string wp_StringsString qclientHostnames [] (by decide) $$ Hflags
  obtain ⟨l9, hl9⟩ : ∃ l', l' = { l8 with clientHostnames := qclientHostnames } := ⟨_, rfl⟩
  rw [show (B l8).take 53 = (B l9).take 53 by rw [hl9]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l9) (hB _) fs 53 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty qclientHostnames) go!"client-cert-allowed-hostname" _ _ _ (by rw [hl9]; rfl) $$ [HF HVclientHostnames] as ⟨HF, HVclientHostnames⟩
  · iframe HF HVclientHostnames; iframe #
  iclear Hok Hstr
  try wp_auto
  -- trusted-ca-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 54 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"TrustedCAFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p)) go!"trusted-ca-file" _ (go!"" : GoString) c.ClientTLSInfo'.TrustedCAFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- auto-tls
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l9) (hB _) fs 55 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientAutoTLS" p) go!"auto-tls" _ false c.ClientAutoTLS' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-cert-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 56 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-cert-file" _ (go!"" : GoString) c.PeerTLSInfo'.CertFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-key-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 57 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"KeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-key-file" _ (go!"" : GoString) c.PeerTLSInfo'.KeyFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-client-cert-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 58 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-client-cert-file" _ (go!"" : GoString) c.PeerTLSInfo'.ClientCertFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-client-key-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 59 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientKeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-client-key-file" _ (go!"" : GoString) c.PeerTLSInfo'.ClientKeyFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-client-cert-auth
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l9) (hB _) fs 60 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertAuth" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-client-cert-auth" _ false c.PeerTLSInfo'.ClientCertAuth' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-trusted-ca-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 61 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"TrustedCAFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-trusted-ca-file" _ (go!"" : GoString) c.PeerTLSInfo'.TrustedCAFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-auto-tls
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l9) (hB _) fs 62 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerAutoTLS" p) go!"peer-auto-tls" _ false c.PeerAutoTLS' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- self-signed-cert-validity
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l9) (hB _) fs 63 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SelfSignedCertValidity" p) go!"self-signed-cert-validity" _ (W64 1) c.SelfSignedCertValidity' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-crl-file
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l9) (hB _) fs 64 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CRLFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-crl-file" _ (go!"" : GoString) c.PeerTLSInfo'.CRLFile' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- peer-cert-allowed-cn
  wp_apply wp_NewStrings as %qpeerCNs HVpeerCNs
  ihave #Hok := flags.StringsValue_ok qpeerCNs
  ihave #Hstr := flags.StringsValue_string wp_StringsString qpeerCNs [] (by decide) $$ Hflags
  obtain ⟨l10, hl10⟩ : ∃ l', l' = { l9 with peerCNs := qpeerCNs } := ⟨_, rfl⟩
  rw [show (B l9).take 65 = (B l10).take 65 by rw [hl10]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l10) (hB _) fs 65 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty qpeerCNs) go!"peer-cert-allowed-cn" _ _ _ (by rw [hl10]; rfl) $$ [HF HVpeerCNs] as ⟨HF, HVpeerCNs⟩
  · iframe HF HVpeerCNs; iframe #
  iclear Hok Hstr
  try wp_auto
  -- peer-cert-allowed-hostname
  wp_apply wp_NewStrings as %qpeerHostnames HVpeerHostnames
  ihave #Hok := flags.StringsValue_ok qpeerHostnames
  ihave #Hstr := flags.StringsValue_string wp_StringsString qpeerHostnames [] (by decide) $$ Hflags
  obtain ⟨l11, hl11⟩ : ∃ l', l' = { l10 with peerHostnames := qpeerHostnames } := ⟨_, rfl⟩
  rw [show (B l10).take 66 = (B l11).take 66 by rw [hl11]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l11) (hB _) fs 66 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty qpeerHostnames) go!"peer-cert-allowed-hostname" _ _ _ (by rw [hl11]; rfl) $$ [HF HVpeerHostnames] as ⟨HF, HVpeerHostnames⟩
  · iframe HF HVpeerHostnames; iframe #
  iclear Hok Hstr
  try wp_auto
  -- cipher-suites
  wp_apply wp_NewStrings as %qcipherSuites HVcipherSuites
  ihave #Hok := flags.StringsValue_ok qcipherSuites
  ihave #Hstr := flags.StringsValue_string wp_StringsString qcipherSuites [] (by decide) $$ Hflags
  obtain ⟨l12, hl12⟩ : ∃ l', l' = { l11 with cipherSuites := qcipherSuites } := ⟨_, rfl⟩
  rw [show (B l11).take 67 = (B l12).take 67 by rw [hl12]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l12) (hB _) fs 67 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty qcipherSuites) go!"cipher-suites" _ _ _ (by rw [hl12]; rfl) $$ [HF HVcipherSuites] as ⟨HF, HVcipherSuites⟩
  · iframe HF HVcipherSuites; iframe #
  iclear Hok Hstr
  try wp_auto
  -- peer-skip-client-san-verification
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l12) (hB _) fs 68 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"SkipClientSANVerify" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p)) go!"peer-skip-client-san-verification" _ false c.PeerTLSInfo'.SkipClientSANVerify' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- tls-min-version
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l12) (hB _) fs 69 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"TlsMinVersion" p) go!"tls-min-version" _ go!"TLS1.2" c.TlsMinVersion' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- tls-max-version
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l12) (hB _) fs 70 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"TlsMaxVersion" p) go!"tls-max-version" _ go!"" c.TlsMaxVersion' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- cors
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl12 ⟨Hsl, -⟩
  wp_auto
  wp_apply newURLs wp_NewURLs (go!"*" : GoString) go!"*" (by decide) _ _ $$ [Hsl] as %qcors HVcors
  · iframe #; iexact Hsl
  ihave #Hok := flags.UniqueURLs_ok qcors
  ihave #Hstr := flags.UniqueURLs_string wp_URLsString qcors (newSt (go!"*" : GoString) go!"*") (newSt_len _ _ (by decide)).1 (newSt_len _ _ (by decide)).2 $$ Hflags
  obtain ⟨l13, hl13⟩ : ∃ l', l' = { l12 with cors := qcors } := ⟨_, rfl⟩
  rw [show (B l12).take 71 = (B l13).take 71 by rw [hl13]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l13) (hB _) fs 71 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty qcors) go!"cors" _ _ _ (by rw [hl13]; rfl) $$ [HF HVcors] as ⟨HF, HVcors⟩
  · iframe HF HVcors; iframe #
  iclear Hok Hstr
  try wp_auto
  -- host-whitelist
  wp_apply newStrs wp_NewUniqueStrings (go!"*" : GoString) [(go!"*" : GoString)] (by decide) as %qhosts HVhosts
  ihave #Hok := flags.UniqueStringsValue_ok qhosts
  ihave #Hstr := flags.UniqueStringsValue_string wp_UStringsString qhosts [(go!"*" : GoString)] (by decide) (by decide) $$ Hflags
  obtain ⟨l14, hl14⟩ : ∃ l', l' = { l13 with hosts := qhosts } := ⟨_, rfl⟩
  rw [show (B l13).take 72 = (B l14).take 72 by rw [hl14]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l14) (hB _) fs 72 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty qhosts) go!"host-whitelist" _ _ _ (by rw [hl14]; rfl) $$ [HF HVhosts] as ⟨HF, HVhosts⟩
  · iframe HF HVhosts; iframe #
  iclear Hok Hstr
  try wp_auto
  -- logger
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l14) (hB _) fs 73 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Logger" p) go!"logger" _ (go!"zap" : GoString) c.Logger' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- log-outputs
  wp_apply newStrs wp_NewUniqueStrings go!"default" [go!"default"] (by decide) as %qlogOutputs HVlogOutputs
  ihave #Hok := flags.UniqueStringsValue_ok qlogOutputs
  ihave #Hstr := flags.UniqueStringsValue_string wp_UStringsString qlogOutputs [go!"default"] (by decide) (by decide) $$ Hflags
  obtain ⟨l15, hl15⟩ : ∃ l', l' = { l14 with logOutputs := qlogOutputs } := ⟨_, rfl⟩
  rw [show (B l14).take 74 = (B l15).take 74 by rw [hl15]; rfl]
  wp_apply flag.wp_Var_bound wp_Var (B l15) (hB _) fs 74 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty qlogOutputs) go!"log-outputs" _ _ _ (by rw [hl15]; rfl) $$ [HF HVlogOutputs] as ⟨HF, HVlogOutputs⟩
  · iframe HF HVlogOutputs; iframe #
  iclear Hok Hstr
  try wp_auto
  -- log-level
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 75 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogLevel" p) go!"log-level" _ lvl c.LogLevel' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- log-format
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 76 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogFormat" p) go!"log-format" _ go!"json" c.LogFormat' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- enable-log-rotation
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 77 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableLogRotation" p) go!"enable-log-rotation" _ false c.EnableLogRotation' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- log-rotation-config-json
  rw [show _root_.Perennial.go_etcd_io.etcd.server.v3.embed.DefaultLogRotationConfig = #c.LogRotationConfigJSON' by subst hc; rfl]
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 78 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogRotationConfigJSON" p) go!"log-rotation-config-json" _ c.LogRotationConfigJSON' c.LogRotationConfigJSON' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- auto-compaction-retention
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 79 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionRetention" p) go!"auto-compaction-retention" _ (go!"0" : GoString) c.AutoCompactionRetention' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- auto-compaction-mode
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 80 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionMode" p) go!"auto-compaction-mode" _ (go!"periodic" : GoString) c.AutoCompactionMode' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- enable-pprof
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 81 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnablePprof" p) go!"enable-pprof" _ false c.EnablePprof' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- metrics
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 82 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Metrics" p) go!"metrics" _ c.Metrics' c.Metrics' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- enable-distributed-tracing
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 83 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableDistributedTracing" p) go!"enable-distributed-tracing" _ false c.EnableDistributedTracing' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- distributed-tracing-address
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 84 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingAddress" p) go!"distributed-tracing-address" _ c.DistributedTracingAddress' c.DistributedTracingAddress' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- distributed-tracing-service-name
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 85 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingServiceName" p) go!"distributed-tracing-service-name" _ c.DistributedTracingServiceName' c.DistributedTracingServiceName' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- distributed-tracing-instance-id
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 86 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingServiceInstanceID" p) go!"distributed-tracing-instance-id" _ (go!"" : GoString) c.DistributedTracingServiceInstanceID' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- distributed-tracing-sampling-rate
  wp_apply flag.wp_IntVar_bound wp_IntVar (B l15) (hB _) fs 87 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingSamplingRatePerMillion" p) go!"distributed-tracing-sampling-rate" _ (W64 0) c.DistributedTracingSamplingRatePerMillion' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- auth-token
  wp_apply flag.wp_StringVar_bound wp_StringVar (B l15) (hB _) fs 88 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AuthToken" p) go!"auth-token" _ c.AuthToken' c.AuthToken' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- bcrypt-cost
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l15) (hB _) fs 89 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BcryptCost" p) go!"bcrypt-cost" _ c.BcryptCost' c.BcryptCost' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- auth-token-ttl
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l15) (hB _) fs 90 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AuthTokenTTL" p) go!"auth-token-ttl" _ c.AuthTokenTTL' c.AuthTokenTTL' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- enable-grpc-gateway
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 91 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableGRPCGateway" p) go!"enable-grpc-gateway" _ c.EnableGRPCGateway' c.EnableGRPCGateway' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- corrupt-check-time
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 92 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CorruptCheckTime" p) go!"corrupt-check-time" _ c.CorruptCheckTime' c.CorruptCheckTime' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- compact-hash-check-time
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 93 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactHashCheckTime" p) go!"compact-hash-check-time" _ c.CompactHashCheckTime' c.CompactHashCheckTime' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- compaction-batch-limit
  wp_apply flag.wp_IntVar_bound wp_IntVar (B l15) (hB _) fs 94 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactionBatchLimit" p) go!"compaction-batch-limit" _ c.CompactionBatchLimit' c.CompactionBatchLimit' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- compaction-sleep-interval
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 95 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactionSleepInterval" p) go!"compaction-sleep-interval" _ c.CompactionSleepInterval' c.CompactionSleepInterval' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- watch-progress-notify-interval
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 96 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WatchProgressNotifyInterval" p) go!"watch-progress-notify-interval" _ c.WatchProgressNotifyInterval' c.WatchProgressNotifyInterval' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- downgrade-check-time
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 97 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DowngradeCheckTime" p) go!"downgrade-check-time" _ c.DowngradeCheckTime' c.DowngradeCheckTime' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- warning-apply-duration
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 98 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WarningApplyDuration" p) go!"warning-apply-duration" _ c.WarningApplyDuration' c.WarningApplyDuration' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- warning-unary-request-duration
  wp_apply flag.wp_DurationVar_bound wp_DurationVar (B l15) (hB _) fs 99 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WarningUnaryRequestDuration" p) go!"warning-unary-request-duration" _ c.WarningUnaryRequestDuration' c.WarningUnaryRequestDuration' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- memory-mlock
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 100 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MemoryMlock" p) go!"memory-mlock" _ c.MemoryMlock' c.MemoryMlock' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- bootstrap-defrag-threshold-megabytes
  wp_apply flag.wp_UintVar_bound wp_UintVar (B l15) (hB _) fs 101 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BootstrapDefragThresholdMegabytes" p) go!"bootstrap-defrag-threshold-megabytes" _ (W64 0) c.BootstrapDefragThresholdMegabytes' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- max-learners
  wp_apply flag.wp_IntVar_bound wp_IntVar (B l15) (hB _) fs 102 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxLearners" p) go!"max-learners" _ (W64 1) c.MaxLearners' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- snapshot-catchup-entries
  wp_apply flag.wp_Uint64Var_bound wp_Uint64Var (B l15) (hB _) fs 103 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCatchUpEntries" p) go!"snapshot-catchup-entries" _ c.SnapshotCatchUpEntries' c.SnapshotCatchUpEntries' (p ↦ c : IProp GF) rfl rfl Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- unsafe-no-fsync
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 104 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"UnsafeNoFsync" p) go!"unsafe-no-fsync" _ false c.UnsafeNoFsync' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- force-new-cluster
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B l15) (hB _) fs 105 [] (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ForceNewCluster" p) go!"force-new-cluster" _ false c.ForceNewCluster' (p ↦ c : IProp GF) rfl (by first | rfl | (subst hc; rfl) | (subst hsc; rfl) | (subst hau; rfl)) Access.access $$ [HF Hc] as ⟨HF, Hc⟩
  · iframe HF Hc
  -- feature-gates
  have hg : c.ServerFeatureGate' = fgOf r.gate := by subst hc; rfl
  rw [hg]
  wp_auto
  have hset : go.typeSetContains
      (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty)
      _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.MutableFeatureGate.ty = true := by
    go_type_set
  simp only [hset, ↓reduceIte]
  wp_auto
  unfold flag.flagsBound
  icases HF with ⟨%st, HF, %hst⟩
  obtain ⟨hf1, hf2⟩ := flag.bindings_fresh (hB l15) (n := 106)
    (b := (go!"feature-gates", fgOf r.gate)) rfl
  wp_apply wp_AddFlag r.gate fs go!"feature-gates" st false serverGateKnown ∅ hf1
    (by rw [flag.flagsBound_names hst.1]; exact hf2) gateLines_len knownLines_len $$ [Hgate HF] as %gates %known ⟨Hgate, -, HF⟩
  · iframe
  rw [show featuregate.addFlagName go!"feature-gates" = go!"feature-gates" from rfl]
  ihave HF := flag.flagsBound_add fs st (B l15) 106 [] _ _ _ _ rfl hst $$ HF
  have hl : l15 = { listenPeer := qlistenPeer, listenClient := qlistenClient, listenClientHttp := qlistenClientHttp, listenMetrics := qlistenMetrics, maxStreams := qmaxStreams, advertisePeer := qadvertisePeer, advertiseClient := qadvertiseClient, endpoints := qendpoints, clientHostnames := qclientHostnames, peerCNs := qpeerCNs, peerHostnames := qpeerHostnames, cipherSuites := qcipherSuites, cors := qcors, hosts := qhosts, logOutputs := qlogOutputs } := by
    simp only [hl15, hl14, hl13, hl12, hl11, hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, hl0]
  have hms : c.MaxConcurrentStreams' = W32 4294967295 := by subst hc; rfl
  rw [hms]
  iapply HΦ $$ %l15
  isplitl [HF]
  · rw [show (B l15).take (106 + 1) = embed.flagBindings p r.secure r.auth r.gate l15 from rfl]
    unfold flag.flagsBound
    iexact HF
  iframe Hc Hsec Hauth Hown Hgate
  unfold embed.ownFlagVals named
  rw [hl]
  iframe

end proof

end EtcdGrove
end Perennial
