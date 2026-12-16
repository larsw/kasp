% Maximum clique: a largest set of nodes that are all adjacent to each other.
% Input: node/1 and edge/2 (read as undirected).
adjacent(X,Y) :- edge(X,Y).
adjacent(Y,X) :- edge(X,Y).
{ in(X) } :- node(X).
:- in(X), in(Y), X < Y, not adjacent(X,Y).
#maximize { 1,X : in(X) }.
#show in/1.
