package main

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Facts, for -whole. Code that runs only if a fact is false is not followed.
//
//	-check  pkg/path.Struct.Field==   the field never holds anything but its type's zero value. The tool checks this for each
//	        root: every store to the field that runs, in the initializers or in what the root reaches, stores a zero value, no
//	        struct is converted to this one from another type, and the field's address is only loaded from and stored to. If
//	        not, it says where, and does not use the fact for that root.
//	-assume pkg/path.Struct.Field==   the same, not checked;
//	        pkg/path.Struct.Field!=S  the string field never holds S, not checked;
//	        CALLER>CALLEE==true       calls of CALLEE in the function CALLER return true, not checked.
//
// An assumption is printed; the script that makes it says why it holds.
// Not seen by -check: stores by reflection, unsafe, assembly.
type fact struct {
	name   string
	field  types.Type // the struct
	index  int
	not    string // if hasNot: != not; else the zero value
	hasNot bool
	check  bool
}

type fieldKey struct {
	t types.Type // canonical
	i int
}

type facts struct {
	list  []*fact
	calls map[[2]*ssa.Function]bool // caller, callee
}

func (a *analysis) parseFacts(byName map[string]*ssa.Function, assume, check []string) bool {
	a.facts.calls = map[[2]*ssa.Function]bool{}
	for i, l := range [][]string{assume, check} {
		for _, s := range l {
			if l, ok := strings.CutSuffix(s, "==true"); ok && i == 0 {
				f, g, _ := strings.Cut(l, ">")
				if byName[f] == nil || byName[g] == nil || byName[g].Signature.Results().Len() != 1 {
					fmt.Println("no such functions:", s)
					return false
				}
				fmt.Printf("assumed: %s returns true to %s\n", g, f)
				a.facts.calls[[2]*ssa.Function{byName[f], byName[g]}] = true
				continue
			}
			fc := &fact{name: s, check: i == 1}
			name, isZero := strings.CutSuffix(s, "==")
			if !isZero {
				if name, fc.not, fc.hasNot = strings.Cut(s, "!="); !fc.hasNot || i == 1 {
					fmt.Println("no fact:", s)
					return false
				}
			}
			if fc.field, fc.index = a.lookupField(name); fc.field == nil {
				fmt.Println("no such field:", name)
				return false
			}
			if i == 0 {
				fmt.Println("assumed:", s)
			}
			a.facts.list = append(a.facts.list, fc)
		}
	}
	return true
}

func (a *analysis) lookupField(name string) (types.Type, int) {
	i := strings.LastIndex(name, ".")
	if i < 0 {
		return nil, 0
	}
	j := strings.LastIndex(name[:i], ".")
	if j < 0 {
		return nil, 0
	}
	p := a.prog.ImportedPackage(name[:j])
	if p == nil || p.Type(name[j+1:i]) == nil {
		return nil, 0
	}
	t := p.Type(name[j+1 : i]).Type()
	if st, ok := t.Underlying().(*types.Struct); ok {
		for k := 0; k < st.NumFields(); k++ {
			if st.Field(k).Name() == name[i+1:] {
				return t, k
			}
		}
	}
	return nil, 0
}

// factOf is the fact about field i of struct type t that still holds in w.
func (a *analysis) factOf(t types.Type, i int, base, w *world) *fact {
	for _, f := range a.facts.list {
		if f.index == i && types.Identical(f.field, t) && w.broken[f] == "" && (base == nil || base.broken[f] == "") {
			return f
		}
	}
	return nil
}

// value is what is known of a value: that it is one of a few constants, or only that it is not a certain string, or is a slice of
// length 0. No constant at all: the value is never computed (a phi before its edges run).
type value struct {
	known bool
	set   []constant.Value // if known; nil stands for nil
	not   *string
	empty bool
}

var unknown, bottom = value{}, value{known: true}

const maxSet = 6

func one(c constant.Value) value { return value{known: true, set: []constant.Value{c}} }
func boolean(b bool) value       { return one(constant.MakeBool(b)) }

func zeroOf(t types.Type) value {
	if b, ok := t.Underlying().(*types.Basic); ok {
		switch {
		case b.Info()&types.IsBoolean != 0:
			return boolean(false)
		case b.Info()&types.IsString != 0:
			return one(constant.MakeString(""))
		case b.Info()&types.IsInteger != 0:
			return one(constant.MakeInt64(0))
		}
		return unknown
	}
	switch t.Underlying().(type) {
	case *types.Struct, *types.Array:
		return unknown
	}
	v := one(nil)
	_, v.empty = t.Underlying().(*types.Slice)
	return v
}

func eq(x, y constant.Value) bool {
	if x == nil || y == nil {
		return x == nil && y == nil
	}
	return x.Kind() == y.Kind() && constant.Compare(x, token.EQL, y)
}

func join(x, y value) value {
	if x.known && len(x.set) == 0 {
		return y
	}
	if y.known && len(y.set) == 0 {
		return x
	}
	r := value{empty: x.empty && y.empty}
	for _, p := range [][2]value{{x, y}, {y, x}} {
		if n := p[0].not; n != nil && differs(p[1], *n) {
			r.not = n
		}
	}
	if x.known && y.known {
		r.known, r.set = true, slices.Clone(x.set)
		for _, c := range y.set {
			if !slices.ContainsFunc(r.set, func(d constant.Value) bool { return eq(c, d) }) {
				r.set = append(r.set, c)
			}
		}
		if len(r.set) > maxSet {
			r.known, r.set = false, nil
		}
	}
	return r
}

// differs: is x known not to be s?
func differs(x value, s string) bool {
	return x.not != nil && *x.not == s || x.known && !slices.ContainsFunc(x.set, func(c constant.Value) bool { return eq(c, constant.MakeString(s)) })
}

// compare is x op y.
func compare(op token.Token, x, y value) value {
	if op != token.EQL && op != token.NEQ && op != token.LSS && op != token.LEQ && op != token.GTR && op != token.GEQ {
		return unknown
	}
	if x.known && y.known && len(x.set) > 0 && len(y.set) > 0 {
		r := bottom
		for _, c := range x.set {
			for _, d := range y.set {
				switch {
				case op == token.EQL || op == token.NEQ:
					r = join(r, boolean(eq(c, d) == (op == token.EQL)))
				case c != nil && d != nil && c.Kind() == d.Kind():
					r = join(r, boolean(constant.Compare(c, op, d)))
				default:
					return unknown
				}
			}
		}
		return r
	}
	for _, p := range [][2]value{{x, y}, {y, x}} {
		if p[0].not != nil && p[1].known && len(p[1].set) == 1 && eq(p[1].set[0], constant.MakeString(*p[0].not)) {
			switch op {
			case token.EQL:
				return boolean(false)
			case token.NEQ:
				return boolean(true)
			}
		}
	}
	return unknown
}

// flow is which blocks and edges of a function run, as far as assertions and facts tell.
type flow struct {
	edge map[[2]int]bool // block index, index of the successor
	in   map[int]bool
}

type eval struct {
	a       *analysis
	base, w *world
	reached map[*ssa.Function]*ssa.Function
	flows   map[*ssa.Function]*flow
	busy    map[*ssa.Function]bool
	results map[resultKey]value // unknown while it is being computed
	params  map[*ssa.Parameter]value
}

type resultKey struct {
	f *ssa.Function
	i int
}

func (a *analysis) newEval(base, w *world, reached map[*ssa.Function]*ssa.Function) *eval {
	return &eval{a, base, w, reached, map[*ssa.Function]*flow{}, map[*ssa.Function]bool{}, map[resultKey]value{}, map[*ssa.Parameter]value{}}
}

// flow is nil while it is being computed.
func (e *eval) flow(f *ssa.Function) *flow {
	if fl, ok := e.flows[f]; ok {
		return fl
	}
	if e.busy[f] {
		return nil
	}
	e.busy[f] = true
	defer delete(e.busy, f)
	fl := &flow{map[[2]int]bool{}, map[int]bool{}}
	if len(f.Blocks) > 0 {
		fl.in[0] = true
	}
	if f.Recover != nil {
		fl.in[f.Recover.Index] = true
	}
	for changed := true; changed; {
		changed = false
		for _, b := range f.Blocks {
			if !fl.in[b.Index] || !e.falls(b) {
				continue
			}
			for k, s := range b.Succs {
				if fl.edge[[2]int{b.Index, k}] {
					continue
				}
				if i, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If); ok {
					if v := e.val(i.Cond, fl, map[ssa.Value]bool{}); v.known && !slices.ContainsFunc(v.set, func(c constant.Value) bool { return constant.BoolVal(c) == (k == 0) }) {
						continue
					}
				}
				fl.edge[[2]int{b.Index, k}] = true
				fl.in[s.Index] = true
				changed = true
			}
		}
	}
	e.flows[f] = fl
	return fl
}

// falls: does b run to its end? Not if it asserts a type that is in no interface.
func (e *eval) falls(b *ssa.BasicBlock) bool {
	for _, in := range b.Instrs {
		if t, ok := in.(*ssa.TypeAssert); ok && !t.CommaOk && !e.a.exists(t.AssertedType, e.base, e.w) {
			return false
		}
	}
	return true
}

func (e *eval) val(v ssa.Value, fl *flow, seen map[ssa.Value]bool) value {
	if seen[v] {
		return bottom
	}
	field := func(t types.Type, i int, ft types.Type) value {
		if f := e.a.factOf(t, i, e.base, e.w); f != nil {
			if f.hasNot {
				return value{not: &f.not}
			}
			return zeroOf(ft)
		}
		return unknown
	}
	switch v := v.(type) {
	case *ssa.Const:
		if v.Value != nil {
			return one(v.Value)
		}
		return zeroOf(v.Type())
	case *ssa.ChangeType:
		return e.val(v.X, fl, seen)
	case *ssa.Phi:
		if fl == nil {
			return unknown
		}
		seen[v] = true
		defer delete(seen, v)
		r := bottom
		b := v.Block()
		for i, p := range b.Preds {
			for k, s := range p.Succs {
				if s == b && fl.edge[[2]int{p.Index, k}] {
					r = join(r, e.val(v.Edges[i], fl, seen))
					break
				}
			}
		}
		return r
	case *ssa.Parameter:
		return e.param(v)
	case *ssa.Field:
		return field(v.X.Type(), v.Field, v.Type())
	case *ssa.UnOp:
		switch v.Op {
		case token.MUL:
			if x, ok := v.X.(*ssa.FieldAddr); ok {
				return field(x.X.Type().Underlying().(*types.Pointer).Elem(), x.Field, v.Type())
			}
		case token.NOT:
			if x := e.val(v.X, fl, seen); x.known {
				r := bottom
				for _, c := range x.set {
					r = join(r, boolean(!constant.BoolVal(c)))
				}
				return r
			}
		}
	case *ssa.BinOp:
		return compare(v.Op, e.val(v.X, fl, seen), e.val(v.Y, fl, seen))
	case *ssa.Extract:
		if t, ok := v.Tuple.(*ssa.TypeAssert); ok && v.Index == 1 && !e.a.exists(t.AssertedType, e.base, e.w) {
			return boolean(false)
		}
		if c, ok := v.Tuple.(*ssa.Call); ok {
			return e.result(c, v.Index)
		}
	case *ssa.Call:
		if b, ok := v.Call.Value.(*ssa.Builtin); ok {
			if b.Name() == "len" && e.val(v.Call.Args[0], fl, seen).empty {
				return one(constant.MakeInt64(0))
			}
			return unknown
		}
		return e.result(v, 0)
	case *ssa.MakeSlice:
		if n, ok := v.Len.(*ssa.Const); ok && n.Int64() == 0 {
			return value{empty: true}
		}
	case *ssa.Slice:
		if p, ok := v.X.Type().Underlying().(*types.Pointer); ok && p.Elem().Underlying().(*types.Array).Len() == 0 {
			return value{empty: true}
		}
	}
	return unknown
}

// param is what the calls that run pass for p, if p's function is only called by name.
func (e *eval) param(p *ssa.Parameter) value {
	if v, ok := e.params[p]; ok {
		return v
	}
	e.params[p] = unknown
	f := p.Parent()
	n := e.a.graph.Nodes[f]
	if n == nil || e.w.avail[f] || e.w.entered[f] || e.base != nil && e.base.avail[f] {
		return unknown
	}
	k := slices.Index(f.Params, p)
	r := bottom
	for _, in := range n.In {
		g := in.Caller.Func
		if _, ok := e.reached[g]; !ok {
			continue
		}
		if in.Site == nil || in.Site.Common().StaticCallee() != f || k >= len(in.Site.Common().Args) {
			return unknown
		}
		fl := e.flow(g)
		x := in.Site.Common().Args[k]
		if x == p || fl != nil && !fl.in[in.Site.Block().Index] {
			continue
		}
		if r = join(r, e.val(x, fl, map[ssa.Value]bool{})); !r.known && r.not == nil && !r.empty {
			return unknown
		}
	}
	if r.known && len(r.set) == 0 {
		return unknown
	}
	e.params[p] = r
	return r
}

// result is result i of a static call: what every return that runs returns.
func (e *eval) result(c *ssa.Call, i int) value {
	g := c.Call.StaticCallee()
	if g == nil {
		return unknown
	}
	if e.a.facts.calls[[2]*ssa.Function{c.Parent(), g}] {
		return boolean(true)
	}
	if len(g.Blocks) == 0 || g.Recover != nil {
		return unknown
	}
	k := resultKey{g, i}
	if v, ok := e.results[k]; ok {
		return v
	}
	e.results[k] = unknown
	fl := e.flow(g)
	if fl == nil {
		return unknown
	}
	r := bottom
	for _, b := range g.Blocks {
		if x, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok && fl.in[b.Index] && e.falls(b) {
			r = join(r, e.val(x.Results[i], fl, map[ssa.Value]bool{}))
		}
	}
	if r.known && len(r.set) == 0 {
		return unknown
	}
	e.results[k] = r
	return r
}

// stored notes the checked facts that the instruction breaks.
func (e *eval) stored(in ssa.Instruction, fl *flow) bool {
	changed := false
	hurt := func(t types.Type, i int, why string) {
		for _, f := range e.a.facts.list {
			if f.check && w0(e.w, f) && (i < 0 || f.index == i) && types.Identical(f.field, t) {
				e.w.broken[f] = fmt.Sprintf("%s in %s at %s", why, in.Parent(), e.a.prog.Fset.Position(in.Pos()))
				changed = true
			}
		}
	}
	switch in := in.(type) {
	case *ssa.FieldAddr:
		t := in.X.Type().Underlying().(*types.Pointer).Elem()
		if f := e.a.factOf(t, in.Field, e.base, e.w); f == nil || !f.check {
			return false
		}
		for _, r := range *in.Referrers() {
			switch r := r.(type) {
			case *ssa.UnOp, *ssa.DebugRef:
			case *ssa.Store:
				if r.Val == in {
					hurt(t, in.Field, "its address is stored")
				} else if !fl.in[r.Block().Index] {
					continue
				} else if v, z := e.val(r.Val, fl, map[ssa.Value]bool{}), zeroOf(r.Val.Type()); !v.known || !z.known || len(v.set) > 1 || len(v.set) == 1 && !eq(v.set[0], z.set[0]) {
					hurt(t, in.Field, "it is stored to")
				}
			default:
				hurt(t, in.Field, "its address is passed on")
			}
		}
	case *ssa.ChangeType, *ssa.Convert:
		v := in.(ssa.Value)
		x := (*in.Operands(nil)[0]).Type()
		for t, s := v.Type(), x; ; {
			if !types.Identical(t, s) {
				if _, ok := t.Underlying().(*types.Struct); ok {
					hurt(t, -1, "a "+s.String()+" is converted")
				}
			}
			p, ok1 := t.Underlying().(*types.Pointer)
			q, ok2 := s.Underlying().(*types.Pointer)
			if !ok1 || !ok2 {
				break
			}
			t, s = p.Elem(), q.Elem()
		}
	}
	return changed
}

func w0(w *world, f *fact) bool { return w.broken[f] == "" }

func (a *analysis) reportFacts(root string, w *world) {
	var out []string
	for _, f := range a.facts.list {
		if !f.check {
			continue
		}
		why := w.broken[f]
		if why == "" {
			why = a.base.broken[f]
		}
		if why != "" {
			out = append(out, fmt.Sprintf("%s: not so, and not used: %s: %s", root, f.name, why))
		} else {
			out = append(out, fmt.Sprintf("%s: checked: %s", root, f.name))
		}
	}
	sort.Strings(out)
	for _, l := range out {
		fmt.Println(l)
	}
}
