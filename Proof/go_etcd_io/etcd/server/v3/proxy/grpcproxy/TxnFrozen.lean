/- Read the proxy's transaction tree from the frozen protobuf decoder output.
The proxy retains every field of a put, including values that validation may reject. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnModel
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozenView

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.grpcproxy

open Iris Iris.BI Iris.ProofMode EtcdPb

mutual
/-- The wire model keeps both branches and all the put options. -/
def txnWire : TxnReqC → txn.TxnModelW
  | .mk cs ss fs _ => ⟨cs.map cmpToM, reqOpsWire ss, reqOpsWire fs⟩

def reqOpWire : ReqOpC → txn.TxnOpW
  | ⟨none, _⟩ => .txn [] [] []
  | ⟨some (.range r), _⟩ => .get (rangeReqToM r)
  | ⟨some (.put r), _⟩ => .put (putReqToM r)
  | ⟨some (.delRange r), _⟩ => .delete (delRangeReqToM r)
  | ⟨some (.txn t), _⟩ => .txn (txnWire t).cmps (txnWire t).thenOps (txnWire t).elseOps

def reqOpsWire : List ReqOpC → List txn.TxnOpW
  | [] => []
  | c :: cs => reqOpWire c :: reqOpsWire cs
end

mutual
/-- Each comparison has the facts needed by FromCompare. Only the comparisons
need empty unknown fields. Each RequestOp must select a member. -/
def txnWireOk : TxnReqC → Prop
  | .mk cs ss fs _ => (∀ c ∈ cs, cmpOkM c ∧ c.uf = []) ∧ reqOpsWireOk ss ∧ reqOpsWireOk fs

def reqOpWireOk : ReqOpC → Prop
  | ⟨none, _⟩ => False
  | ⟨some (.txn t), _⟩ => txnWireOk t
  | ⟨some _, _⟩ => True

def reqOpsWireOk : List ReqOpC → Prop
  | [] => True
  | c :: cs => reqOpWireOk c ∧ reqOpsWireOk cs
end

mutual
/-- The content facts on the client's encoded request suffice at every depth. -/
theorem txnWireOk_of_valid : ∀ t : TxnReqC, txnReqOkM t → txnReqUfNil t → txnWireOk t
  | .mk cs ss fs uf, h, hu => by
    simp only [txnReqOkM] at h
    simp only [txnReqUfNil, txnReqLevels, List.mem_append, List.mem_cons] at hu
    simp only [txnWireOk]
    refine ⟨fun c hc => ⟨h.1 c hc, ?_⟩, reqOpsWireOk_of_valid ss h.2.1 ?_,
      reqOpsWireOk_of_valid fs h.2.2 ?_⟩
    · exact hu (cmpSchema, c.uf) (.inl (.inl (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))))
    · exact fun p hp => hu p (.inl (.inr hp))
    · exact fun p hp => hu p (.inr hp)

theorem reqOpWireOk_of_valid : ∀ c : ReqOpC, reqOpOkM c →
    (∀ p ∈ reqOpLevels c, p.2 = []) → reqOpWireOk c
  | ⟨none, _⟩, h, _ => by simp only [reqOpOkM] at h
  | ⟨some (.txn t), _⟩, h, hu => by
    simp only [reqOpLevels, List.mem_cons] at hu
    simp only [reqOpOkM] at h
    exact txnWireOk_of_valid t h (fun p hp => hu p (.inr hp))
  | ⟨some (.put _), _⟩, _, _ => trivial
  | ⟨some (.range _), _⟩, _, _ => trivial
  | ⟨some (.delRange _), _⟩, _, _ => trivial

theorem reqOpsWireOk_of_valid : ∀ cs : List ReqOpC, reqOpsOkM cs →
    (∀ p ∈ reqOpsLevels cs, p.2 = []) → reqOpsWireOk cs
  | [], _, _ => trivial
  | c :: cs, h, hu => by
    simp only [reqOpsLevels, List.mem_append] at hu
    simp only [reqOpsOkM] at h
    exact ⟨reqOpWireOk_of_valid c h.1 (fun p hp => hu p (.inl hp)),
      reqOpsWireOk_of_valid cs h.2 (fun p hp => hu p (.inr hp))⟩
end

mutual
/-- Forgetting the extra wire fields recovers the client's transaction model. -/
theorem txnWire_toModel : ∀ t : TxnReqC, (txnWire t).toModel = txnReqToM t
  | .mk cs ss fs _ => by
    simp only [txnWire, txn.TxnModelW.toModel, txnReqToM, reqOpsWire_toOps ss, reqOpsWire_toOps fs]

theorem reqOpWire_toOp : ∀ c : ReqOpC, (reqOpWire c).toOp = reqOpToM c
  | ⟨none, _⟩ => rfl
  | ⟨some (.range _), _⟩ => rfl
  | ⟨some (.put _), _⟩ => rfl
  | ⟨some (.delRange _), _⟩ => rfl
  | ⟨some (.txn t), _⟩ => by
    simp only [reqOpWire, reqOpToM, txn.TxnOpW.toOp, ← txnWire_toModel t, txn.TxnModelW.toModel]

theorem reqOpsWire_toOps : ∀ cs : List ReqOpC, txn.TxnOpW.toOps (reqOpsWire cs) = reqOpsToM cs
  | [] => rfl
  | c :: cs => by
    simp only [reqOpsWire, txn.TxnOpW.toOps, reqOpsToM, reqOpWire_toOp c, reqOpsWire_toOps cs]
end

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

theorem cmpsRoC_atEach (ps : List Loc) (cs : List CmpC) (h : ∀ c ∈ cs, cmpOkM c ∧ c.uf = []) :
    ([∗list] p;c ∈ ps;cs, cmpRoC (GF := GF) p c) ⊢ atEach compareFrozenAt ps (cs.map cmpToM) := by
  unfold atEach
  iintro #H
  ihave %hlen := BigSepL2.bigSepL2_length $$ H
  isplitl []
  · ipureintro; simpa using hlen
  imodintro
  iintro %i %p %m %hp %hm
  rw [List.getElem?_map] at hm
  cases hc : cs[i]? with
  | none => rw [hc] at hm; cases hm
  | some c =>
    rw [hc] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    unfold compareFrozenAt
    iexists c
    isplitl []
    · iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ p c => cmpRoC (GF := GF) p c) hp hc)
      iexact H
    ipureintro; exact ⟨hm, h c (List.mem_of_getElem? hc)⟩

mutual
theorem reqOpRoC_requestAt [go_etcd_io.etcd.client.v3.Assumptions] (p : Loc) :
    ∀ (c : ReqOpC) (n : Nat), reqOpWireOk c → reqOpDepth c ≤ n →
    reqOpRoC (GF := GF) p c ⊢ requestAt n p (reqOpWire c)
  | ⟨none, _⟩, _, h, _ => by simp only [reqOpWireOk] at h
  | ⟨some (.range r), _⟩, _, _, _ => by
    simp only [reqOpRoC, reqOpURo, reqOpWire, requestAt, requestWith]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨rfl, -⟩ := hiv
    imodintro
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    iapply rangeReqRoC_rangeReqAt; iexact HQ
  | ⟨some (.put r), _⟩, _, _, _ => by
    simp only [reqOpRoC, reqOpURo, reqOpWire, requestAt, requestWith]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨rfl, -⟩ := hiv
    imodintro
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    iapply putReqRoC_putReqAt; iexact HQ
  | ⟨some (.delRange r), _⟩, _, _, _ => by
    simp only [reqOpRoC, reqOpURo, reqOpWire, requestAt, requestWith]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨rfl, -⟩ := hiv
    imodintro
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    iapply delRangeReqRoC_deleteReqAt; iexact HQ
  | ⟨some (.txn t), _⟩, n, h, hd => by
    simp only [reqOpWireOk] at h
    simp only [reqOpDepth] at hd
    simp only [reqOpRoC, reqOpURo, reqOpWire, requestAt, requestWith]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨rfl, -⟩ := hiv
    imodintro
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    isplitl []
    · rw [txnReqRoC_eq] at *
      icases HQ with ⟨$, -⟩
    iapply txnReqRoC_txnAt_of_depth q t n h (by omega); iexact HQ

theorem txnReqRoC_txnAt_of_depth [go_etcd_io.etcd.client.v3.Assumptions] (p : Loc) :
    ∀ (t : TxnReqC) (n : Nat), txnWireOk t → txnReqDepth t ≤ n →
    txnReqRoC (GF := GF) p t ⊢ txnAt n p (txnWire t).cmps (txnWire t).thenOps (txnWire t).elseOps
  | .mk cs ss fs _, n, h, hd => by
    simp only [txnReqDepth] at hd
    cases n with
    | zero => omega
    | succ n =>
      simp only [txnWireOk] at h
      obtain ⟨hc, hs, hf⟩ := h
      simp only [txnReqRoC, txnAt, txnWire]
      iintro ⟨%hp, ⟨⟨%s1, %ps1, #A1, #A2, #A3⟩, ⟨%s2, %ps2, #B1, #B2, #B3⟩,
        ⟨%s3, %ps3, #C1, #C2, #C3⟩⟩, -, -⟩
      imodintro
      isplitl []
      · ipureintro; exact hp
      iexists s1, s2, s3, ps1, ps2, ps3
      iframe A1 A2 B1 B2 C1 C2
      isplitl []
      · iapply cmpsRoC_atEach ps1 cs hc; iexact A3
      isplitl []
      · iapply reqOpsRoC_atEach ps2 ss n hs (by omega); iexact B3
      iapply reqOpsRoC_atEach ps3 fs n hf (by omega); iexact C3

theorem reqOpsRoC_atEach [go_etcd_io.etcd.client.v3.Assumptions] :
    ∀ (ps : List Loc) (cs : List ReqOpC) (n : Nat),
    reqOpsWireOk cs → reqOpsDepth cs ≤ n →
    reqOpsRoC (GF := GF) ps cs ⊢ atEach (requestAt n) ps (reqOpsWire cs)
  | [], [], _, _, _ => by
    simp only [atEach, reqOpsWire]
    iintro -
    isplitl []
    · ipureintro; rfl
    imodintro
    iintro %i %p %x %hp
    simp at hp
  | p :: ps, c :: cs, n, h, hd => by
    simp only [reqOpsDepth] at hd
    simp only [reqOpsWireOk] at h
    simp only [reqOpsRoC, reqOpsWire]
    iintro ⟨#Hc, #Hcs⟩
    ihave #Ht := reqOpsRoC_atEach ps cs n h.2 (by omega) $$ Hcs
    iunfold atEach at Ht
    icases Ht with ⟨%hlen, #Hall⟩
    unfold atEach
    isplitl []
    · ipureintro; simp [hlen]
    imodintro
    iintro %i %q %x %hq %hx
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hx
      subst q; subst x
      iapply reqOpRoC_requestAt p c n h.1 (by omega); iexact Hc
    | succ i =>
      iapply Hall $$ %i %q %x %(by simpa using hq) %(by simpa using hx)
  | [], _ :: _, _, _, _ => by simp only [reqOpsRoC]; iintro H; iexfalso; iexact H
  | _ :: _, [], _, _, _ => by simp only [reqOpsRoC]; iintro H; iexfalso; iexact H
end

/-- The decoder's own nesting depth suffices for conversion of every branch. -/
theorem txnReqRoC_txnAt [go_etcd_io.etcd.client.v3.Assumptions] (p : Loc) (t : TxnReqC) (h : txnWireOk t) :
    txnReqRoC (GF := GF) p t ⊢
      txnAt (txnReqDepth t) p (txnWire t).cmps (txnWire t).thenOps (txnWire t).elseOps :=
  txnReqRoC_txnAt_of_depth p t _ h (Nat.le_refl _)

end Perennial.EtcdGrove.grpcproxy
end
