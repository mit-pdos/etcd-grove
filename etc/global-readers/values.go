package main

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// -values (not with -whole): a call of a function value enters only the functions that the value can be. VTA merges what all callers of
// (*sync.Once).Do pass, so that in a large program every Do is every other; this mode asks instead where the value at the call comes from:
//
//   - a function, a closure, nil: itself; a conversion, a phi: its operands; a call's result: what the callees return;
//   - a parameter: what the reached callers pass. If it was captured by a closure, the frame it belongs to may be of a run that the root did
//     not start: what every caller in the program passes. The same for a captured variable, but of a closure that is only called where it is made;
//   - a package variable, a struct field: every value that any function of the program stores there, reached or not, if nothing but loads
//     and stores is done with the address. A field is that of all structs with the same underlying type (a conversion keeps it);
//   - the result of sync.OnceFunc(f), OnceValue(f), OnceValues(f): the closure they return, and f. These three keep f to
//     themselves (sync/oncefunc.go), so their own call of it is not followed again, unless VTA's edges (below) led to the closure;
//   - an element of a slice, an array or a map: every function of its type that any function of the program puts in one;
//   - otherwise, a value of a named function type: whatever any function of the program converts to the type.
//
// For any other value (an assertion, something received from a channel, a load through a pointer) VTA's edges are used, as without -values.
// A function value that reached code converts to an interface, gives to a function without a Go body or to one of the three counts as
// called; if we do not know what it is, every function of its type that is used as a value does.
//
// Assumed besides main.go's: no function value is stored by reflection, unsafe or assembly, and no function that takes one is called so.
type values struct {
	a       *analysis
	fields  typeutil.Map // struct type -> *[]slot
	globals map[*ssa.Global]*slot
	taken   map[*ssa.Function]bool // used as a value anywhere
	loose   bool                   // VTA's edges led into a closure of sync.OnceFunc
	parent  map[*ssa.Function]*ssa.Function
	root    *ssa.Function
	elems   typeutil.Map // type of a function -> *slot: what is stored in any slice, array or map of such functions
	named   typeutil.Map // named type of a function -> *slot: what is converted to it
}

type slot struct {
	vals []ssa.Value
	open bool // its address goes elsewhere
}

func isFunc(t types.Type) bool {
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

// field is the slot of field i of the struct type t (or pointer to one).
func (x *values) field(t types.Type, i int) *slot {
	s := untagged(structOf(t))
	l, _ := x.fields.At(s).(*[]slot)
	if l == nil {
		n := make([]slot, s.NumFields())
		l = &n
		x.fields.Set(s, l)
	}
	return &(*l)[i]
}

func (x *values) elem(m *typeutil.Map, t types.Type) *slot {
	s, _ := m.At(t).(*slot)
	if s == nil {
		s = &slot{}
		m.Set(t, s)
	}
	return s
}

// untagged: a conversion may change the tags of a struct type.
func untagged(s *types.Struct) *types.Struct {
	if s == nil {
		return nil
	}
	var fs []*types.Var
	tags := false
	for i := 0; i < s.NumFields(); i++ {
		fs = append(fs, s.Field(i))
		tags = tags || s.Tag(i) != ""
	}
	if !tags {
		return s
	}
	return types.NewStruct(fs, nil)
}

func structOf(t types.Type) *types.Struct {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	s, _ := t.Underlying().(*types.Struct)
	return s
}

func newValues(a *analysis) *values {
	x := &values{a: a, globals: map[*ssa.Global]*slot{}, taken: map[*ssa.Function]bool{}}
	for f := range a.fns {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				site, isCall := in.(ssa.CallInstruction)
				for _, op := range in.Operands(nil) {
					switch g := (*op).(type) {
					case *ssa.Function:
						if !(isCall && op == &site.Common().Value) {
							x.taken[g] = true
						}
					case *ssa.Global:
						if !isFunc(g.Type().Underlying().(*types.Pointer).Elem()) {
							continue
						}
						if x.globals[g] == nil {
							x.globals[g] = &slot{}
						}
						x.globals[g].use(in, g)
					}
				}
				switch in := in.(type) {
				case *ssa.FieldAddr:
					if isFunc(structOf(in.X.Type()).Field(in.Field).Type()) {
						s := x.field(in.X.Type(), in.Field)
						for _, r := range *in.Referrers() {
							s.use(r, in)
						}
					}
				case *ssa.IndexAddr:
					if t := in.Type().Underlying().(*types.Pointer).Elem(); isFunc(t) {
						for _, r := range *in.Referrers() {
							x.elem(&x.elems, t).use(r, in)
						}
					}
				case *ssa.MapUpdate:
					for _, v := range []ssa.Value{in.Key, in.Value} {
						if isFunc(v.Type()) {
							x.elem(&x.elems, v.Type()).vals = append(x.elem(&x.elems, v.Type()).vals, v)
						}
					}
				case *ssa.ChangeType:
					if isFunc(in.Type()) {
						s := x.elem(&x.named, in.Type())
						s.vals = append(s.vals, in.X)
					}
					// the same fields, but another type to the map: a type parameter's
					if s, t := untagged(structOf(in.X.Type())), untagged(structOf(in.Type())); s != nil && t != nil && !types.Identical(s, t) {
						for i := 0; i < s.NumFields() && i < t.NumFields(); i++ {
							x.field(s, i).open, x.field(t, i).open = true, true
						}
					}
				}
			}
		}
	}
	return x
}

func (s *slot) use(in ssa.Instruction, addr ssa.Value) {
	switch in := in.(type) {
	case *ssa.Store:
		if in.Val != addr {
			s.vals = append(s.vals, in.Val)
			return
		}
	case *ssa.UnOp, *ssa.DebugRef:
		return
	}
	s.open = true
}

// of: the functions that v can be; false if we cannot tell. captured: v may belong to a frame that the root did not start.
func (x *values) of(v ssa.Value, captured bool) (map[*ssa.Function]bool, bool) {
	out := map[*ssa.Function]bool{}
	ok := x.collect(v, captured, out, map[passKey]bool{})
	return out, ok
}

func (x *values) collect(v ssa.Value, captured bool, out map[*ssa.Function]bool, seen map[passKey]bool) bool {
	if x.trace(v, captured, out, seen) {
		return true
	}
	if _, ok := types.Unalias(v.Type()).(*types.Named); ok {
		for _, w := range x.elem(&x.named, v.Type()).vals {
			if !x.collect(w, true, out, seen) {
				return false
			}
		}
		return true
	}
	return false
}

func (x *values) trace(v ssa.Value, captured bool, out map[*ssa.Function]bool, seen map[passKey]bool) bool {
	if seen[passKey{v, captured}] {
		return true
	}
	seen[passKey{v, captured}] = true
	all := func(vs []ssa.Value, captured bool) bool {
		for _, w := range vs {
			if !x.collect(w, captured, out, seen) {
				return false
			}
		}
		return true
	}
	slotOf := func(s *slot) bool { return s != nil && !s.open && all(s.vals, true) }
	a := x.a
	switch v := v.(type) {
	case *ssa.Function:
		out[v] = true
		return true
	case *ssa.MakeClosure:
		out[v.Fn.(*ssa.Function)] = true
		return true
	case *ssa.Const:
		return true
	case *ssa.ChangeType:
		return x.collect(v.X, captured, out, seen)
	case *ssa.Phi:
		return all(v.Edges, captured)
	case *ssa.Field:
		return slotOf(x.field(v.X.Type(), v.Field))
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return false
		}
		switch addr := v.X.(type) {
		case *ssa.Global:
			return slotOf(x.globals[addr])
		case *ssa.FieldAddr:
			return slotOf(x.field(addr.X.Type(), addr.Field))
		case *ssa.IndexAddr:
			return slotOf(x.elem(&x.elems, v.Type()))
		case *ssa.Alloc, *ssa.FreeVar:
			vals, ok := a.cell(addr)
			_, free := addr.(*ssa.FreeVar)
			return ok && all(vals, captured || free && !a.here(v.Parent()))
		}
	case *ssa.FreeVar:
		vals, ok := a.bound(v)
		return ok && all(vals, captured || !a.here(v.Parent()))
	case *ssa.Call:
		return x.results(v, 0, captured, out, seen)
	case *ssa.Index:
		return slotOf(x.elem(&x.elems, v.Type()))
	case *ssa.Lookup:
		return slotOf(x.elem(&x.elems, v.Type()))
	case *ssa.Extract:
		switch v.Tuple.(type) {
		case *ssa.Lookup, *ssa.Next:
			return slotOf(x.elem(&x.elems, v.Type()))
		}
		if c, ok := v.Tuple.(*ssa.Call); ok {
			return x.results(c, v.Index, captured, out, seen)
		}
	case *ssa.Parameter:
		f := v.Parent()
		n := a.graph.Nodes[f]
		if n == nil || f == x.root {
			return false
		}
		k := slices.Index(f.Params, v)
		for _, e := range n.In {
			if _, reached := x.parent[e.Caller.Func]; !reached && !captured {
				continue
			}
			if e.Site == nil {
				return false
			}
			args, i := e.Site.Common().Args, k
			if e.Site.Common().IsInvoke() {
				i-- // the receiver is not among them
			}
			if i < 0 || i >= len(args) || !x.collect(args[i], captured, out, seen) {
				return false
			}
		}
		return true
	}
	return false
}

func (x *values) results(c *ssa.Call, i int, captured bool, out map[*ssa.Function]bool, seen map[passKey]bool) bool {
	if g := c.Call.StaticCallee(); g != nil && onceOf(g) {
		if len(g.AnonFuncs) == 0 {
			return false
		}
		out[g.AnonFuncs[0]] = true
		return x.collect(c.Call.Args[0], captured, out, seen)
	}
	var callees []*ssa.Function
	for _, e := range x.a.edgesOf(c.Parent())[c] {
		callees = append(callees, e.Callee.Func)
	}
	if len(callees) == 0 { // VTA saw no value made that could be called: by the types, then
		if !c.Call.IsInvoke() {
			return false
		}
		for f := range x.a.fns {
			if r := f.Signature.Recv(); r != nil && f.Name() == c.Call.Method.Name() && types.Implements(r.Type(), c.Call.Value.Type().Underlying().(*types.Interface)) {
				callees = append(callees, f)
			}
		}
	}
	for _, g := range callees {
		if len(g.Blocks) == 0 {
			return false
		}
		for _, b := range g.Blocks {
			if r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
				// the callee's frame may be of a run that the root did not start if the caller's is
				if i >= len(r.Results) || !x.collect(r.Results[i], captured, out, seen) {
					return false
				}
			}
		}
	}
	return true
}

// inOnce: f is written in sync.OnceFunc, OnceValue or OnceValues.
func inOnce(f *ssa.Function) bool {
	for ; f.Parent() != nil; f = f.Parent() {
		if onceOf(f.Parent()) {
			return true
		}
	}
	return false
}

// given calls add for the functions that the instruction hands to code we do not follow.
func (x *values) given(in ssa.Instruction, add func(*ssa.Function)) {
	hand := func(v ssa.Value) {
		if !isFunc(v.Type()) {
			return
		}
		fs, ok := x.of(v, false)
		for f := range fs {
			add(f)
		}
		if !ok {
			for f := range x.taken {
				if types.Identical(f.Signature, v.Type().Underlying()) {
					add(f)
				}
			}
		}
	}
	switch in := in.(type) {
	case *ssa.MakeInterface:
		hand(in.X)
	case ssa.CallInstruction:
		if g := in.Common().StaticCallee(); g != nil && (len(g.Blocks) == 0 || onceOf(g)) {
			for _, v := range in.Common().Args {
				hand(v)
			}
		}
	}
}

// calls enters what f's calls of function values can be. It is asked again whenever more is reached.
func (x *values) calls(f *ssa.Function, add func(*ssa.Function)) {
	edges := x.a.edgesOf(f)
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			c, ok := in.(ssa.CallInstruction)
			if !ok || c.Common().IsInvoke() || c.Common().StaticCallee() != nil || inOnce(f) && !x.loose {
				continue
			}
			if _, ok := c.Common().Value.(*ssa.Builtin); ok {
				continue
			}
			if fs, ok := x.of(c.Common().Value, false); ok {
				for g := range fs {
					add(g)
				}
				continue
			}
			for _, e := range edges[c] {
				x.loose = x.loose || inOnce(e.Callee.Func)
				add(e.Callee.Func)
			}
		}
	}
}
