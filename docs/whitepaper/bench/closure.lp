% Transitive closure of a chain: stratified, evaluated entirely by the grounder.
#const n = 300.
node(1..n).
edge(X,X+1) :- node(X), X < n.
path(X,Y) :- edge(X,Y).
path(X,Z) :- path(X,Y), edge(Y,Z).
paths(N) :- N = #count{X,Y : path(X,Y)}.
#show paths/1.
