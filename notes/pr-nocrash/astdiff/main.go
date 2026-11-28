package main

// astdiff BASEDIR HEADDIR FILE...: per file, the funcs/types whose code (comments dropped) differs.
import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"os"
	"path/filepath"
)

func decls(path string) map[string]string {
	m := map[string]string{}
	src, err := os.ReadFile(path)
	if err != nil {
		return m
	}
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, path, src, 0)
	if err != nil {
		return m
	}
	pr := func(n any) string {
		var b bytes.Buffer
		printer.Fprint(&b, fs, n)
		return b.String()
	}
	for _, d := range f.Decls {
		switch d := d.(type) {
		case *ast.FuncDecl:
			name := d.Name.Name
			if d.Recv != nil && len(d.Recv.List) > 0 {
				t := d.Recv.List[0].Type
				if s, ok := t.(*ast.StarExpr); ok {
					t = s.X
				}
				if ix, ok := t.(*ast.IndexExpr); ok {
					t = ix.X
				}
				if id, ok := t.(*ast.Ident); ok {
					name = id.Name + "." + name
				}
			}
			d.Doc = nil
			m["func "+name] = pr(d)
		case *ast.GenDecl:
			for _, s := range d.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					s.Doc, s.Comment = nil, nil
					m["type "+s.Name.Name] = pr(s)
				case *ast.ValueSpec:
					s.Doc, s.Comment = nil, nil
					for _, n := range s.Names {
						m["var "+n.Name] = pr(s)
					}
				}
			}
		}
	}
	return m
}

func main() {
	base, head := os.Args[1], os.Args[2]
	for _, f := range os.Args[3:] {
		a, b := decls(filepath.Join(base, f)), decls(filepath.Join(head, f))
		for k, v := range a {
			if w, ok := b[k]; !ok {
				fmt.Printf("%s\t%s\tremoved\n", f, k)
			} else if v != w {
				fmt.Printf("%s\t%s\tchanged\n", f, k)
			}
		}
		for k := range b {
			if _, ok := a[k]; !ok {
				fmt.Printf("%s\t%s\tadded\n", f, k)
			}
		}
	}
}
