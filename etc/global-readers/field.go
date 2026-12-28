package main

import (
	"fmt"
	"go/types"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The second check, -field pkg/path.Struct.Field: in every function a root reaches (reach, as for the variables), an
// interface-typed field is never left or set nil. For net/http.Server.Handler: nothing the root runs builds an
// http.Server that would serve http.DefaultServeMux. Reported are
//   - a Struct (or a struct or array holding one by value) that is allocated and used before its field is stored, a package
//     variable holding one, and a store of a whole Struct;
//   - a store to the field of a value not shown to be non-nil. Shown: a conversion to the interface, a successful type
//     assertion, a parameter for which every reached caller passes such a value, a call all of whose callees return one,
//     a local variable that only holds such values, an alternative of such values.
//
// So a value the check cannot follow is reported, never assumed. Not seen: stores by reflection, unsafe or assembly.
type fieldCheck struct {
	a      *analysis
	typ    types.Type
	index  int
	parent map[*ssa.Function]*ssa.Function
	seen   map[ssa.Value]bool
	bad    []string
	good   []string
}

func (a *analysis) fieldCheck(root *ssa.Function, name string) (*fieldCheck, bool) {
	i := strings.LastIndex(name, ".")
	j := strings.LastIndex(name[:i], ".")
	p := a.prog.ImportedPackage(name[:j])
	if p == nil || p.Type(name[j+1:i]) == nil {
		return nil, false
	}
	c := &fieldCheck{a: a, typ: p.Type(name[j+1 : i]).Type(), index: -1}
	st, ok := c.typ.Underlying().(*types.Struct)
	if !ok {
		return nil, false
	}
	for k := 0; k < st.NumFields(); k++ {
		if st.Field(k).Name() == name[i+1:] && types.IsInterface(st.Field(k).Type()) {
			c.index = k
		}
	}
	if c.index < 0 {
		return nil, false
	}
	c.parent, _ = a.reach(root)
	globals := map[*ssa.Global]bool{}
	for f := range c.parent {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				c.instr(f, in, globals)
			}
		}
	}
	sort.Strings(c.bad)
	sort.Strings(c.good)
	return c, true
}

func (c *fieldCheck) say(f *ssa.Function, in ssa.Instruction, what string) string {
	return fmt.Sprintf("%s in %s at %s", what, f, c.a.prog.Fset.Position(in.Pos()))
}

func (c *fieldCheck) instr(f *ssa.Function, in ssa.Instruction, globals map[*ssa.Global]bool) {
	for _, op := range in.Operands(nil) {
		if g, ok := (*op).(*ssa.Global); ok && !globals[g] && holds(g.Type().(*types.Pointer).Elem(), c.typ, map[types.Type]bool{}) {
			globals[g] = true
			c.bad = append(c.bad, c.say(f, in, "uses the package variable "+g.String()))
		}
	}
	switch in := in.(type) {
	case *ssa.Alloc:
		t := in.Type().(*types.Pointer).Elem()
		if types.Identical(t, c.typ) {
			if c.setFirst(in) {
				c.good = append(c.good, c.say(f, in, "sets the field"))
			} else {
				c.bad = append(c.bad, c.say(f, in, "may use one without setting the field"))
			}
		} else if holds(t, c.typ, map[types.Type]bool{}) {
			c.bad = append(c.bad, c.say(f, in, "allocates a "+t.String()+", which holds one"))
		}
	case *ssa.MakeSlice:
		if holds(in.Type().Underlying().(*types.Slice).Elem(), c.typ, map[types.Type]bool{}) {
			c.bad = append(c.bad, c.say(f, in, "makes a slice of them"))
		}
	case *ssa.Store:
		if holds(in.Val.Type(), c.typ, map[types.Type]bool{}) {
			c.bad = append(c.bad, c.say(f, in, "stores a whole one"))
		}
		if fa, ok := in.Addr.(*ssa.FieldAddr); ok && c.isField(fa) {
			c.seen = map[ssa.Value]bool{}
			if why := c.nonNil(in.Val); why != "" {
				c.bad = append(c.bad, c.say(f, in, "sets the field to a value not shown non-nil ("+why+")"))
			}
		}
	case *ssa.FieldAddr:
		if c.isField(in) {
			for _, r := range *in.Referrers() {
				switch r := r.(type) {
				case *ssa.UnOp, *ssa.DebugRef:
				case *ssa.Store:
					if r.Val == in {
						c.bad = append(c.bad, c.say(f, in, "keeps the field's address"))
					}
				default:
					c.bad = append(c.bad, c.say(f, in, "passes on the field's address"))
				}
			}
		}
	}
}

func (c *fieldCheck) isField(fa *ssa.FieldAddr) bool {
	return fa.Field == c.index && types.Identical(fa.X.Type().Underlying().(*types.Pointer).Elem(), c.typ)
}

// holds: a value of type t contains one of type s, not through a pointer.
func holds(t, s types.Type, seen map[types.Type]bool) bool {
	if types.Identical(t, s) {
		return true
	}
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holds(u.Field(i).Type(), s, seen) {
				return true
			}
		}
	case *types.Array:
		return holds(u.Elem(), s, seen)
	}
	return false
}

// setFirst: a store to the field comes before every use of al that is not a field's address.
func (c *fieldCheck) setFirst(al *ssa.Alloc) bool {
	var set []ssa.Instruction
	for _, r := range *al.Referrers() {
		if fa, ok := r.(*ssa.FieldAddr); ok && c.isField(fa) {
			for _, s := range *fa.Referrers() {
				if s, ok := s.(*ssa.Store); ok && s.Addr == fa {
					set = append(set, s)
				}
			}
		}
	}
	at := func(in ssa.Instruction) int {
		for i, x := range in.Block().Instrs {
			if x == in {
				return i
			}
		}
		panic("not in its block")
	}
	for _, r := range *al.Referrers() {
		switch r.(type) {
		case *ssa.FieldAddr, *ssa.DebugRef:
			continue
		}
		ok := false
		for _, s := range set {
			if s.Block() == r.Block() && at(s) < at(r) || s.Block() != r.Block() && s.Block().Dominates(r.Block()) {
				ok = true
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// nonNil is empty if the interface value v is shown non-nil, else why not.
func (c *fieldCheck) nonNil(v ssa.Value) string {
	if c.seen[v] {
		return ""
	}
	c.seen[v] = true
	pos := func(v ssa.Value) string { return c.a.prog.Fset.Position(v.Pos()).String() }
	switch v := v.(type) {
	case *ssa.MakeInterface:
		return ""
	case *ssa.ChangeInterface:
		return c.nonNil(v.X)
	case *ssa.TypeAssert:
		if !v.CommaOk {
			return ""
		}
	case *ssa.Const:
		return "nil"
	case *ssa.Phi:
		for _, e := range v.Edges {
			if why := c.nonNil(e); why != "" {
				return why
			}
		}
		return ""
	case *ssa.UnOp:
		if vals, ok := c.a.cell(v.X); ok && len(vals) > 0 {
			if _, isAlloc := v.X.(*ssa.Alloc); isAlloc {
				return "a local variable at " + pos(v) // could be read before it is set
			}
		}
		return fmt.Sprintf("a load of %s at %s", v.X, pos(v))
	case *ssa.Call:
		return c.returns(v, 0)
	case *ssa.Extract:
		if call, ok := v.Tuple.(*ssa.Call); ok {
			return c.returns(call, v.Index)
		}
	case *ssa.Parameter:
		f := v.Parent()
		k := -1
		for i, p := range f.Params {
			if p == v {
				k = i
			}
		}
		n := c.a.graph.Nodes[f]
		callers := 0
		if n != nil {
			for _, e := range n.In {
				if _, ok := c.parent[e.Caller.Func]; !ok {
					continue
				}
				if e.Site == nil || e.Site.Common().StaticCallee() != f || k >= len(e.Site.Common().Args) {
					return fmt.Sprintf("a parameter of %s, called indirectly by %s", f, e.Caller.Func)
				}
				callers++
				if why := c.nonNil(e.Site.Common().Args[k]); why != "" {
					return fmt.Sprintf("%s, passed by %s to %s", why, e.Caller.Func, f)
				}
			}
		}
		if callers == 0 {
			return "a parameter of " + f.String() + ", which no reached function calls"
		}
		return ""
	}
	return fmt.Sprintf("%T at %s", v, pos(v))
}

func (c *fieldCheck) returns(call *ssa.Call, k int) string {
	callees := 0
	if n := c.a.graph.Nodes[call.Parent()]; n != nil {
		for _, e := range n.Out {
			if e.Site != ssa.CallInstruction(call) {
				continue
			}
			callees++
			g := e.Callee.Func
			if g.Blocks == nil {
				return "a result of " + g.String()
			}
			for _, b := range g.Blocks {
				if r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
					if why := c.nonNil(r.Results[k]); why != "" {
						return why + ", returned by " + g.String()
					}
				}
			}
		}
	}
	if callees == 0 {
		return "a result of an unknown function"
	}
	return ""
}

func (a *analysis) runFields(byName map[string]*ssa.Function, name string, roots, controls []string) int {
	status := 0
	for i, names := range [][]string{roots, controls} {
		for _, n := range names {
			f := byName[n]
			if f == nil || f.Blocks == nil {
				fmt.Printf("%s: no such function with a body\n", n)
				status = 2
				continue
			}
			c, ok := a.fieldCheck(f, name)
			if !ok {
				fmt.Println("no such field of an interface type:", name)
				return 2
			}
			fmt.Printf("%s %s: reaches %d functions; %s: %d set at once, %d reported\n", []string{"root", "control"}[i], n, len(c.parent), name, len(c.good), len(c.bad))
			for _, s := range c.good {
				fmt.Println("    ok:", s)
			}
			for _, s := range c.bad {
				fmt.Println("    REPORTED:", s)
			}
			if (i == 0) != (len(c.bad) == 0) {
				status = max(status, 1)
			}
		}
	}
	fmt.Println(map[int]string{0: "OK: nothing reported for a root; something for every control", 1: "FAILED", 2: "ERROR"}[status])
	return status
}
