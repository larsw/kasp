% 3-coloring of a pseudo-random graph with n nodes and about 2n edges (deterministic).
#const n = 100.
node(1..n).
edge(X,Y) :- node(X), node(Y), X < Y, (X * 7919 + Y * 104729) \ n < 4.
col(X,red) | col(X,green) | col(X,blue) :- node(X).
:- edge(X,Y), col(X,C), col(Y,C).
#show col/2.
