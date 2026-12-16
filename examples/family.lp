% Family relations derived from parent/2: ancestors, grandparents, siblings and first cousins.
% Input: parent(Parent,Child), male(P), female(P).
ancestor(X,Y) :- parent(X,Y).
ancestor(X,Z) :- parent(X,Y), ancestor(Y,Z).
grandparent(X,Z) :- parent(X,Y), parent(Y,Z).
grandfather(X,Z) :- grandparent(X,Z), male(X).
grandmother(X,Z) :- grandparent(X,Z), female(X).
sibling(X,Y) :- parent(P,X), parent(P,Y), X != Y.
cousin(X,Y) :- parent(P,X), parent(Q,Y), sibling(P,Q).
#show ancestor/2.
#show grandparent/2.
#show grandfather/2.
#show grandmother/2.
#show sibling/2.
#show cousin/2.
